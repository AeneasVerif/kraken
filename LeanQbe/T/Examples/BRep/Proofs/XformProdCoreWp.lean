/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.XformProd
public import LeanQbe.T.Examples.BRep.Spec.XformProd
public import LeanQbe.T.Examples.BRep.Proofs.XformProdMath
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
# FrameCalc V2.10 Core WP Proofs for Phase 6 Wave P6-1 `XformProd`
  (`BRep/Proofs/XformProdCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats` overrides, `100%` `#assert_std3`) WP proofs for functions `1`–`10`
of `BRep/Src/XformProd.lean`: `mat_det_sign`, `check_ortho_mat`, `make_cayley_rot_z`,
`make_cayley_quat`, `make_mirror_plane`, `compose_mat`, `check_verts_wf`, `check_planes_wf`,
`apply_points`, and `apply_planes`.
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
open LeanQbe.T.Examples.BRep.Src.XformProd
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Shared Load/Store, BitVec, Range, & Separation-Logic Array Helpers -/

/-- Opaque wrapper hiding a postcondition from `fsteps_nogrp` auto-application. -/
public structure XpHoldQ (P : Prop) : Prop where
  val : P

public theorem wp_load64_xp {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem wp_store64_xp {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

private theorem wp_load64_m0 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (a + 0#64 * 8)) k) m := by
  have heq : a + (0#64 : BitVec 64) * 8 = a := by simp
  rw [heq]; exact ⟨v, h, hk⟩

private theorem wp_load64_mk {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a idx off v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hoff : idx * 8 = off) (h : loadVal m i64 (a + off) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (a + idx * 8)) k) m := hoff ▸ ⟨v, h, hk⟩

private theorem wp_store64_m0 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var (a + 0#64 * 8)) k) m := by
  have heq : a + (0#64 : BitVec 64) * 8 = a := by simp
  rw [heq]; exact ⟨hok, hk⟩

private theorem wp_store64_mk {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a idx off : BitVec 64} {k : Expr Val Cont rs}
    (hoff : idx * 8 = off) (hok : storeOk m i64 (a + off))
    (hk : wp Γ Q X k (storeMem m i64 (a + off) v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var (a + idx * 8)) k) m := hoff ▸ ⟨hok, hk⟩

private theorem wp_store64_m0_eq {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v v' a : BitVec 64} {k : Expr Val Cont rs}
    (hv : v = v') (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v')) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var (a + 0#64 * 8)) k) m := by
  subst hv; exact wp_store64_m0 hok hk

private theorem wp_store64_mk_eq {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v v' a idx off : BitVec 64} {k : Expr Val Cont rs}
    (hv : v = v') (hoff : idx * 8 = off) (hok : storeOk m i64 (a + off))
    (hk : wp Γ Q X k (storeMem m i64 (a + off) v')) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var (a + idx * 8)) k) m := by
  subst hv; exact wp_store64_mk hoff hok hk

private theorem wp_store64_xp_eq {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v v' a : BitVec 64} {k : Expr Val Cont rs}
    (hv : v = v') (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v')) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := by
  subst hv; exact ⟨hok, hk⟩

public theorem bv64_ofNat_toNat_xp {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_add1_toNat_xp {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem bv64_mul32_xp (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

public theorem bv64_mul64_xp (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

public theorem bv64_mul128_xp (base i : BitVec 64) :
    base + i * (128 : BitVec 64) = base + BitVec.ofNat 64 (128 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

public theorem bv64_ofInt_toInt_xp {v : Int} (hv : xformInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; unfold xformInI64Range at hv; omega

private theorem bv64_toInt_inRange_xp (x : BitVec 64) : xformInI64Range x.toInt := by
  unfold xformInI64Range; have h1 := x.le_toInt; have h2 := x.toInt_lt; constructor <;> omega

private theorem bv64_ofInt_toNat_int_xp {v : Int} (hv : xformInI64Range v) :
    ((BitVec.ofInt 64 v).toNat : Int) = if 0 ≤ v then v else v + 2 ^ 64 := by
  have h1 := bv64_ofInt_toInt_xp hv
  rw [BitVec.toInt_eq_toNat_cond] at h1
  have hlt := (BitVec.ofInt 64 v).isLt
  unfold xformInI64Range at hv; split at h1 <;> split <;> omega

public theorem bv64_ofInt_eq_iff_xp {a b : Int}
    (ha : xformInI64Range a) (hb : xformInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h; have hi := congrArg BitVec.toInt h
    rw [bv64_ofInt_toInt_xp ha, bv64_ofInt_toInt_xp hb] at hi; exact hi
  · intro h; subst h; rfl

private theorem bv64_ofInt_eq_zero_iff_xp {v : Int} (hv : xformInI64Range v) :
    BitVec.ofInt 64 v = 0#64 ↔ v = 0 := by
  have hz : (0#64 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  rw [hz]; exact bv64_ofInt_eq_iff_xp hv (by unfold xformInI64Range; omega)

private theorem bv64_ofInt_slt_true_iff_xp {a b : Int}
    (ha : xformInI64Range a) (hb : xformInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, bv64_ofInt_toInt_xp ha, bv64_ofInt_toInt_xp hb]

private theorem bv64_ofInt_slt_false_iff_xp {a b : Int}
    (ha : xformInI64Range a) (hb : xformInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false ↔ b ≤ a := by
  have h := bv64_ofInt_slt_true_iff_xp ha hb
  cases hcmp : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b)
  · simp only [hcmp, Bool.false_eq_true, false_iff] at h
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hcmp, true_iff] at h
    exact ⟨fun hf => (by cases hf), fun hle => by omega⟩

private theorem bv64_ofInt_sle_true_iff_xp {a b : Int}
    (ha : xformInI64Range a) (hb : xformInI64Range b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = true ↔ a ≤ b := by
  rw [BitVec.sle_iff_toInt_le, bv64_ofInt_toInt_xp ha, bv64_ofInt_toInt_xp hb]

private theorem bv64_ofInt_sle_false_iff_xp {a b : Int}
    (ha : xformInI64Range a) (hb : xformInI64Range b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = false ↔ b < a := by
  have h := bv64_ofInt_sle_true_iff_xp ha hb
  cases hcmp : (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b)
  · simp only [hcmp, Bool.false_eq_true, false_iff] at h
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hcmp, true_iff] at h
    exact ⟨fun hf => (by cases hf), fun hlt => by omega⟩

public theorem bv64_ofInt_mul_xp (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem bv64_ofInt_add_xp (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_add, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod_def]; omega

public theorem bv64_ofInt_sub_xp (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod_def]; omega

private theorem bv64_zero_sub_ofInt_xp (a : Int) :
    0#64 - BitVec.ofInt 64 a = BitVec.ofInt 64 (-a) := by
  have h0 : (0#64 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  rw [h0, bv64_ofInt_sub_xp]; simp

public theorem bv64_ofInt_toInt_eq_xp (x : BitVec 64) :
    BitVec.ofInt 64 x.toInt = x := BitVec.ofInt_toInt

public theorem bv64_ofNat_toNat_eq_xp (x : BitVec 64) :
    BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_xp x.isLt)

public theorem bv64_ofNat_eq_ofInt_xp (n : Nat) :
    BitVec.ofNat 64 n = BitVec.ofInt 64 (n : Int) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

private theorem bv64_shift_le_iff_xp {v : Int} (hv : xformInI64Range v)
    {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔
      (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have h := bv64_ofInt_toNat_int_xp hv; unfold xformInI64Range at hv
  split at h
  · have : (BitVec.ofInt 64 v).toNat = v.toNat := by omega
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hsum : (BitVec.ofInt 64 v).toNat + B =
        if -(B : Int) ≤ v then (v + (B : Int)).toNat + 2 ^ 64
        else (v + (B : Int) + 2 ^ 64).toNat := by split <;> omega
    rw [hsum]; split
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_range_ok {v : Int} {B S : Nat} (hv : xformInI64Range v)
    (hB : B < 2 ^ 60) (hS : S = 2 * B)
    (h : ¬ BitVec.toNat (BitVec.ofNat 64 S) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    -(B : Int) ≤ v ∧ v ≤ (B : Int) := by
  rw [bv64_ofNat_toNat_xp (by omega), bv64_ofNat_toNat_xp (by omega)] at h
  exact (bv64_shift_le_iff_xp hv hB).mp (by omega)

private theorem bv64_range_fail {v : Int} {B S : Nat} (hv : xformInI64Range v)
    (hB : B < 2 ^ 60) (hS : S = 2 * B)
    (h : BitVec.toNat (BitVec.ofNat 64 S) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    ¬ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  rw [bv64_ofNat_toNat_xp (by omega), bv64_ofNat_toNat_xp (by omega)] at h
  intro hb; have := (bv64_shift_le_iff_xp hv hB).mpr hb; omega

public theorem bv64_coord_ok_xp {v : Int} (hv : xformInI64Range v)
    (h : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    xformInCoordBound v := bv64_range_ok hv (B := 262144) (S := 524288) (by omega) rfl h

public theorem bv64_coord_fail_xp {v : Int} (hv : xformInI64Range v)
    (h : BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    ¬ xformInCoordBound v := bv64_range_fail hv (B := 262144) (S := 524288) (by omega) rfl h

public theorem bv64_bv_coord_ok_xp {x : BitVec 64}
    (h : ¬ BitVec.toNat (524288 : BitVec 64) <
      (x.toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    xformInCoordBound x.toInt :=
  bv64_coord_ok_xp (bv64_toInt_inRange_xp x) (by rw [BitVec.ofInt_toInt]; exact h)

public theorem bv64_bv_coord_fail_xp {x : BitVec 64}
    (h : BitVec.toNat (524288 : BitVec 64) <
      (x.toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    ¬ xformInCoordBound x.toInt :=
  bv64_coord_fail_xp (bv64_toInt_inRange_xp x) (by rw [BitVec.ofInt_toInt]; exact h)

private theorem bv64_bv_cayley_ok_xp {x : BitVec 64}
    (h : ¬ BitVec.toNat (512 : BitVec 64) <
      (x.toNat + BitVec.toNat (256 : BitVec 64)) % 2 ^ 64) :
    -xformCayleyBound ≤ x.toInt ∧ x.toInt ≤ xformCayleyBound :=
  bv64_range_ok (bv64_toInt_inRange_xp x) (B := 256) (S := 512) (by omega) rfl
    (by rw [BitVec.ofInt_toInt]; exact h)

private theorem bv64_bv_cayley_fail_xp {x : BitVec 64}
    (h : BitVec.toNat (512 : BitVec 64) <
      (x.toNat + BitVec.toNat (256 : BitVec 64)) % 2 ^ 64) :
    ¬ (-xformCayleyBound ≤ x.toInt ∧ x.toInt ≤ xformCayleyBound) :=
  bv64_range_fail (bv64_toInt_inRange_xp x) (B := 256) (S := 512) (by omega) rfl
    (by rw [BitVec.ofInt_toInt]; exact h)

private theorem bv64_bv_quat_ok_xp {x : BitVec 64}
    (h : ¬ BitVec.toNat (256 : BitVec 64) <
      (x.toNat + BitVec.toNat (128 : BitVec 64)) % 2 ^ 64) :
    -xformQuatBound ≤ x.toInt ∧ x.toInt ≤ xformQuatBound :=
  bv64_range_ok (bv64_toInt_inRange_xp x) (B := 128) (S := 256) (by omega) rfl
    (by rw [BitVec.ofInt_toInt]; exact h)

private theorem bv64_bv_quat_fail_xp {x : BitVec 64}
    (h : BitVec.toNat (256 : BitVec 64) <
      (x.toNat + BitVec.toNat (128 : BitVec 64)) % 2 ^ 64) :
    ¬ (-xformQuatBound ≤ x.toInt ∧ x.toInt ≤ xformQuatBound) :=
  bv64_range_fail (bv64_toInt_inRange_xp x) (B := 128) (S := 256) (by omega) rfl
    (by rw [BitVec.ofInt_toInt]; exact h)

private theorem bv64_planeD26_ok_xp {v : Int} (hv : xformInI64Range v)
    (h : ¬ BitVec.toNat (134217728 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (67108864 : BitVec 64)) % 2 ^ 64) :
    xformInPlaneD26Bound v :=
  bv64_range_ok hv (B := 67108864) (S := 134217728) (by omega) rfl h

private theorem bv64_planeD26_fail_xp {v : Int} (hv : xformInI64Range v)
    (h : BitVec.toNat (134217728 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (67108864 : BitVec 64)) % 2 ^ 64) :
    ¬ xformInPlaneD26Bound v :=
  bv64_range_fail hv (B := 67108864) (S := 134217728) (by omega) rfl h

private theorem bv64_planeD38_ok_xp {v : Int} (hv : xformInI64Range v)
    (h : ¬ BitVec.toNat (549755813888 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (274877906944 : BitVec 64)) % 2 ^ 64) :
    xformInPlaneD38Bound v :=
  bv64_range_ok hv (B := 274877906944) (S := 549755813888) (by omega) rfl h

private theorem bv64_planeD38_fail_xp {v : Int} (hv : xformInI64Range v)
    (h : BitVec.toNat (549755813888 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (274877906944 : BitVec 64)) % 2 ^ 64) :
    ¬ xformInPlaneD38Bound v :=
  bv64_range_fail hv (B := 274877906944) (S := 549755813888) (by omega) rfl h

private theorem bv64_or_eq_zero_iff_xp (x y : BitVec 64) :
    (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  constructor
  · intro h; constructor
    · apply BitVec.eq_of_getElem_eq; intro k hk
      have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢; exact h1.1
    · apply BitVec.eq_of_getElem_eq; intro k hk
      have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢; exact h1.2
  · rintro ⟨rfl, rfl⟩; rfl

public theorem bv64_or3_eq_zero_iff_xp (x y z : BitVec 64) :
    ((x ||| y) ||| z) = 0#64 ↔ x = 0#64 ∧ y = 0#64 ∧ z = 0#64 := by
  rw [bv64_or_eq_zero_iff_xp, bv64_or_eq_zero_iff_xp, and_assoc]

public theorem fail6_iff_xp {P : Prop} (hNot : ¬ P) : (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

public theorem fail5_iff_xp {P : Prop} (hNot : ¬ P) : (5#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

public theorem array64_eight_eq_xp (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
       cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) := by
  simp only [array64, sep_emp]; sep_perm!

private theorem array64_four_eq_xp (p w0 w1 w2 w3 : BitVec 64) :
    array64 p [w0, w1, w2, w3] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
       cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) := by
  simp only [array64, sep_emp]; sep_perm!

private theorem array64_sixteen_eq_xp
    (p w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
       cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7 ⋆ cell64 (p + 64#64) w8 ⋆
       cell64 (p + 72#64) w9 ⋆ cell64 (p + 80#64) w10 ⋆ cell64 (p + 88#64) w11 ⋆
       cell64 (p + 96#64) w12 ⋆ cell64 (p + 104#64) w13 ⋆ cell64 (p + 112#64) w14 ⋆
       cell64 (p + 120#64) w15) := by
  simp only [array64, sep_emp]; sep_perm!

public theorem xformMat3RoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {M : XformMat3Model}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → XformMat3RoAt p M mR) :
    XformMat3RoAt p M m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨hIn, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩
  exact ⟨hIn, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6,
    loadVal_frame hEq l7, loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10,
    loadVal_frame hEq l11, loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14,
    loadVal_frame hEq l15⟩

public theorem xformVertRoArrayAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {base : BitVec 64} {vs : List XformVertModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → XformVertRoArrayAt base vs mR) :
    XformVertRoArrayAt base vs m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hRo := hR mR hRm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  refine ⟨hRo.1, fun i hi => ?_⟩
  rcases hRo.2 i hi with ⟨h0, h1, h2, h3, l0, l1, l2, l3⟩
  exact ⟨h0, h1, h2, h3, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3⟩

public theorem xformPlaneRoArrayAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {base : BitVec 64} {pls : List XformPlaneModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → XformPlaneRoArrayAt base pls mR) :
    XformPlaneRoArrayAt base pls m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hRo := hR mR hRm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  refine ⟨hRo.1, fun i hi => ?_⟩
  rcases hRo.2 i hi with ⟨h0, h1, h2, h3, h4, h5, h6, h7, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5,
    loadVal_frame hEq l6, loadVal_frame hEq l7⟩

private theorem xformMat3Slot_store {p : BitVec 64} (M : XformMat3Model) (hIn : XformMat3InI64 M)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (XformMat3Slot p ⋆ R) m) :
    let m1  := storeMem m   i64 p          (BitVec.ofInt 64 M.m00)
    let m2  := storeMem m1  i64 (p + 8#64) (BitVec.ofInt 64 M.m01)
    let m3  := storeMem m2  i64 (p + 16#64) (BitVec.ofInt 64 M.m02)
    let m4  := storeMem m3  i64 (p + 24#64) (BitVec.ofInt 64 M.m10)
    let m5  := storeMem m4  i64 (p + 32#64) (BitVec.ofInt 64 M.m11)
    let m6  := storeMem m5  i64 (p + 40#64) (BitVec.ofInt 64 M.m12)
    let m7  := storeMem m6  i64 (p + 48#64) (BitVec.ofInt 64 M.m20)
    let m8  := storeMem m7  i64 (p + 56#64) (BitVec.ofInt 64 M.m21)
    let m9  := storeMem m8  i64 (p + 64#64) (BitVec.ofInt 64 M.m22)
    let m10 := storeMem m9  i64 (p + 72#64) (BitVec.ofInt 64 M.s)
    let m11 := storeMem m10 i64 (p + 80#64) (BitVec.ofInt 64 M.tx)
    let m12 := storeMem m11 i64 (p + 88#64) (BitVec.ofInt 64 M.ty)
    let m13 := storeMem m12 i64 (p + 96#64) (BitVec.ofInt 64 M.tz)
    let m14 := storeMem m13 i64 (p + 104#64) (BitVec.ofInt 64 M.detSign)
    let m15 := storeMem m14 i64 (p + 112#64) (BitVec.ofInt 64 M.pad0)
    let m16 := storeMem m15 i64 (p + 120#64) (BitVec.ofInt 64 M.pad1)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ storeOk m8 i64 (p + 64#64) ∧
    storeOk m9 i64 (p + 72#64) ∧ storeOk m10 i64 (p + 80#64) ∧ storeOk m11 i64 (p + 88#64) ∧
    storeOk m12 i64 (p + 96#64) ∧ storeOk m13 i64 (p + 104#64) ∧ storeOk m14 i64 (p + 112#64) ∧
    storeOk m15 i64 (p + 120#64) ∧ (XformMat3At p M ⋆ R) m16 := by
  dsimp only
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15], _, harr =>
    rw [array64_sixteen_eq_xp] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7 ⋆ cell64 (p + 64#64) w8 ⋆
        cell64 (p + 72#64) w9 ⋆ cell64 (p + 80#64) w10 ⋆ cell64 (p + 88#64) w11 ⋆
        cell64 (p + 96#64) w12 ⋆ cell64 (p + 104#64) w13 ⋆ cell64 (p + 112#64) w14 ⋆
        cell64 (p + 120#64) w15) ⋆ R) m := sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ := store_cell64 (BitVec.ofInt 64 M.m00) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (BitVec.ofInt 64 M.m01)
      (fperm% m1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (BitVec.ofInt 64 M.m02)
      (fperm% m2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (BitVec.ofInt 64 M.m10)
      (fperm% m3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    obtain ⟨ok4, m5⟩ := store_cell64 (BitVec.ofInt 64 M.m11)
      (fperm% m4 : (cell64 (p + 32#64) w4 ⋆ _) _)
    obtain ⟨ok5, m6⟩ := store_cell64 (BitVec.ofInt 64 M.m12)
      (fperm% m5 : (cell64 (p + 40#64) w5 ⋆ _) _)
    obtain ⟨ok6, m7⟩ := store_cell64 (BitVec.ofInt 64 M.m20)
      (fperm% m6 : (cell64 (p + 48#64) w6 ⋆ _) _)
    obtain ⟨ok7, m8⟩ := store_cell64 (BitVec.ofInt 64 M.m21)
      (fperm% m7 : (cell64 (p + 56#64) w7 ⋆ _) _)
    obtain ⟨ok8, m9⟩ := store_cell64 (BitVec.ofInt 64 M.m22)
      (fperm% m8 : (cell64 (p + 64#64) w8 ⋆ _) _)
    obtain ⟨ok9, m10⟩ := store_cell64 (BitVec.ofInt 64 M.s)
      (fperm% m9 : (cell64 (p + 72#64) w9 ⋆ _) _)
    obtain ⟨ok10, m11⟩ := store_cell64 (BitVec.ofInt 64 M.tx)
      (fperm% m10 : (cell64 (p + 80#64) w10 ⋆ _) _)
    obtain ⟨ok11, m12⟩ := store_cell64 (BitVec.ofInt 64 M.ty)
      (fperm% m11 : (cell64 (p + 88#64) w11 ⋆ _) _)
    obtain ⟨ok12, m13⟩ := store_cell64 (BitVec.ofInt 64 M.tz)
      (fperm% m12 : (cell64 (p + 96#64) w12 ⋆ _) _)
    obtain ⟨ok13, m14⟩ := store_cell64 (BitVec.ofInt 64 M.detSign)
      (fperm% m13 : (cell64 (p + 104#64) w13 ⋆ _) _)
    obtain ⟨ok14, m15⟩ := store_cell64 (BitVec.ofInt 64 M.pad0)
      (fperm% m14 : (cell64 (p + 112#64) w14 ⋆ _) _)
    obtain ⟨ok15, m16⟩ := store_cell64 (BitVec.ofInt 64 M.pad1)
      (fperm% m15 : (cell64 (p + 120#64) w15 ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15,
      ?_⟩
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp (by
      show ((cell64 p (BitVec.ofInt 64 M.m00) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 M.m01) ⋆
        cell64 (p + 16#64) (BitVec.ofInt 64 M.m02) ⋆ cell64 (p + 24#64) (BitVec.ofInt 64 M.m10) ⋆
        cell64 (p + 32#64) (BitVec.ofInt 64 M.m11) ⋆ cell64 (p + 40#64) (BitVec.ofInt 64 M.m12) ⋆
        cell64 (p + 48#64) (BitVec.ofInt 64 M.m20) ⋆ cell64 (p + 56#64) (BitVec.ofInt 64 M.m21) ⋆
        cell64 (p + 64#64) (BitVec.ofInt 64 M.m22) ⋆ cell64 (p + 72#64) (BitVec.ofInt 64 M.s) ⋆
        cell64 (p + 80#64) (BitVec.ofInt 64 M.tx) ⋆ cell64 (p + 88#64) (BitVec.ofInt 64 M.ty) ⋆
        cell64 (p + 96#64) (BitVec.ofInt 64 M.tz) ⋆
        cell64 (p + 104#64) (BitVec.ofInt 64 M.detSign) ⋆
        cell64 (p + 112#64) (BitVec.ofInt 64 M.pad0) ⋆
        cell64 (p + 120#64) (BitVec.ofInt 64 M.pad1)) ⋆ R) _; exact fperm% m16)
    exact sep_iff.mpr ⟨mA, mB, hu', hdj',
      ⟨hIn, by unfold xformMat3Words; rw [array64_sixteen_eq_xp]; exact hA'⟩, hB'⟩

private theorem xformVertSlot_store {p : BitVec 64} (v : XformVertModel)
    (hx : xformInI64Range v.x) (hy : xformInI64Range v.y)
    (hz : xformInI64Range v.z) (hw : xformInI64Range v.w)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (XformVertSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofInt 64 v.x)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 v.y)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 v.z)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 v.w)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ (XformVertAt p v ⋆ R) m4 := by
  dsimp only
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3], _, harr =>
    rw [array64_four_eq_xp] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3) ⋆ R) m := sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ := store_cell64 (BitVec.ofInt 64 v.x) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (BitVec.ofInt 64 v.y)
      (fperm% m1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (BitVec.ofInt 64 v.z)
      (fperm% m2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (BitVec.ofInt 64 v.w)
      (fperm% m3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ?_⟩
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp (by
      show ((cell64 p (BitVec.ofInt 64 v.x) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 v.y) ⋆
        cell64 (p + 16#64) (BitVec.ofInt 64 v.z) ⋆
        cell64 (p + 24#64) (BitVec.ofInt 64 v.w)) ⋆ R) _; exact fperm% m4)
    exact sep_iff.mpr ⟨mA, mB, hu', hdj',
      ⟨hx, hy, hz, hw, by rw [array64_four_eq_xp]; exact hA'⟩, hB'⟩

public theorem xformVertArrayAt_append {p : BitVec 64} (xs ys : List XformVertModel) :
    XformVertArrayAt p (xs ++ ys) =
      (XformVertArrayAt p xs ⋆ XformVertArrayAt (p + BitVec.ofNat 64 (32 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil =>
    funext m; simp only [List.nil_append, XformVertArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
    funext m
    have hptr : p + 32#64 + BitVec.ofNat 64 (32 * xs.length) =
        p + BitVec.ofNat 64 (32 * (xs.length + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
    simp only [List.cons_append, XformVertArrayAt, List.length_cons]
    rw [ih (p := p + 32#64), hptr]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem xformVertSlots_split_add {p : BitVec 64} (a b : Nat) :
    XformVertSlots p (a + b) =
      (XformVertSlots p a ⋆ XformVertSlots (p + BitVec.ofNat 64 (32 * a)) b) := by
  induction a generalizing p with
  | zero =>
    funext m; simp only [Nat.zero_add, XformVertSlots, Nat.mul_zero, BitVec.add_zero]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    funext m
    have h1 : k + 1 + b = (k + b) + 1 := by omega
    have hPtr : p + 32#64 + BitVec.ofNat 64 (32 * k) =
        p + BitVec.ofNat 64 (32 * (k + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [h1]; simp only [XformVertSlots]; rw [ih (p := p + 32#64), hPtr]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem xformVertSlots_append_one {base : BitVec 64} {xs : List XformVertModel}
    {rem : Nat} (hrem : 0 < rem) (v : XformVertModel)
    (hx : xformInI64Range v.x) (hy : xformInI64Range v.y)
    (hz : xformInI64Range v.z) (hw : xformInI64Range v.w)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (XformVertArrayAt base xs ⋆
      XformVertSlots (base + BitVec.ofNat 64 (32 * xs.length)) rem ⋆ R) m) :
    let p := base + BitVec.ofNat 64 (32 * xs.length)
    let m1 := storeMem m i64 p (BitVec.ofInt 64 v.x)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 v.y)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 v.z)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 v.w)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧
    (XformVertArrayAt base (xs ++ [v]) ⋆
      XformVertSlots (base + BitVec.ofNat 64 (32 * (xs.length + 1))) (rem - 1) ⋆ R) m4 := by
  dsimp only
  obtain ⟨k, hk⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
  rw [hk] at hm; simp only [XformVertSlots] at hm
  have hSl : (XformVertSlot (base + BitVec.ofNat 64 (32 * xs.length)) ⋆
      (XformVertArrayAt base xs ⋆
       XformVertSlots (base + BitVec.ofNat 64 (32 * xs.length) + 32#64) k ⋆ R)) m := by fperm hm
  obtain ⟨ok0, ok1, ok2, ok3, hm4⟩ := xformVertSlot_store v hx hy hz hw hSl
  refine ⟨ok0, ok1, ok2, ok3, ?_⟩
  rw [xformVertArrayAt_append]; simp only [XformVertArrayAt]
  have hPtr : base + BitVec.ofNat 64 (32 * xs.length) + 32#64 =
      base + BitVec.ofNat 64 (32 * (xs.length + 1)) := by
    rw [BitVec.add_assoc]; congr 1; wnf_omega
  have hkEq : rem - 1 = k := by omega
  rw [← hPtr, hkEq]; fperm hm4

private theorem xformPlaneSlot_store {p : BitVec 64} (pl : XformPlaneModel)
    (ha : xformInI64Range pl.a) (hb : xformInI64Range pl.b)
    (hc : xformInI64Range pl.c) (hd : xformInI64Range pl.d)
    (hsc : xformInI64Range pl.scale) (hi : pl.instanceId < 2 ^ 64)
    (hsf : pl.srcFaceId < 2 ^ 64) (hmir : pl.mirrorFlip < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (XformPlaneSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofInt 64 pl.a)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 pl.b)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 pl.c)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 pl.d)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofInt 64 pl.scale)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 pl.instanceId)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 pl.srcFaceId)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 pl.mirrorFlip)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ (XformPlaneAt p pl ⋆ R) m8 := by
  dsimp only
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _, harr =>
    rw [array64_eight_eq_xp] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) ⋆ R) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ := store_cell64 (BitVec.ofInt 64 pl.a) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (BitVec.ofInt 64 pl.b)
      (fperm% m1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (BitVec.ofInt 64 pl.c)
      (fperm% m2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (BitVec.ofInt 64 pl.d)
      (fperm% m3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    obtain ⟨ok4, m5⟩ := store_cell64 (BitVec.ofInt 64 pl.scale)
      (fperm% m4 : (cell64 (p + 32#64) w4 ⋆ _) _)
    obtain ⟨ok5, m6⟩ := store_cell64 (BitVec.ofNat 64 pl.instanceId)
      (fperm% m5 : (cell64 (p + 40#64) w5 ⋆ _) _)
    obtain ⟨ok6, m7⟩ := store_cell64 (BitVec.ofNat 64 pl.srcFaceId)
      (fperm% m6 : (cell64 (p + 48#64) w6 ⋆ _) _)
    obtain ⟨ok7, m8⟩ := store_cell64 (BitVec.ofNat 64 pl.mirrorFlip)
      (fperm% m7 : (cell64 (p + 56#64) w7 ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ?_⟩
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp (by
      show ((cell64 p (BitVec.ofInt 64 pl.a) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 pl.b) ⋆
        cell64 (p + 16#64) (BitVec.ofInt 64 pl.c) ⋆ cell64 (p + 24#64) (BitVec.ofInt 64 pl.d) ⋆
        cell64 (p + 32#64) (BitVec.ofInt 64 pl.scale) ⋆
        cell64 (p + 40#64) (BitVec.ofNat 64 pl.instanceId) ⋆
        cell64 (p + 48#64) (BitVec.ofNat 64 pl.srcFaceId) ⋆
        cell64 (p + 56#64) (BitVec.ofNat 64 pl.mirrorFlip)) ⋆ R) _; exact fperm% m8)
    exact sep_iff.mpr ⟨mA, mB, hu', hdj',
      ⟨ha, hb, hc, hd, hsc, hi, hsf, hmir, by rw [array64_eight_eq_xp]; exact hA'⟩, hB'⟩

public theorem xformPlaneArrayAt_append {p : BitVec 64} (xs ys : List XformPlaneModel) :
    XformPlaneArrayAt p (xs ++ ys) =
      (XformPlaneArrayAt p xs ⋆ XformPlaneArrayAt (p + BitVec.ofNat 64 (64 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil =>
    funext m; simp only [List.nil_append, XformPlaneArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
    funext m
    have hptr : p + 64#64 + BitVec.ofNat 64 (64 * xs.length) =
        p + BitVec.ofNat 64 (64 * (xs.length + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
    simp only [List.cons_append, XformPlaneArrayAt, List.length_cons]
    rw [ih (p := p + 64#64), hptr]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem xformPlaneSlots_split_add {p : BitVec 64} (a b : Nat) :
    XformPlaneSlots p (a + b) =
      (XformPlaneSlots p a ⋆ XformPlaneSlots (p + BitVec.ofNat 64 (64 * a)) b) := by
  induction a generalizing p with
  | zero =>
    funext m; simp only [Nat.zero_add, XformPlaneSlots, Nat.mul_zero, BitVec.add_zero]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    funext m
    have h1 : k + 1 + b = (k + b) + 1 := by omega
    have hPtr : p + 64#64 + BitVec.ofNat 64 (64 * k) =
        p + BitVec.ofNat 64 (64 * (k + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [h1]; simp only [XformPlaneSlots]; rw [ih (p := p + 64#64), hPtr]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem xformPlaneSlots_append_one {base : BitVec 64} {xs : List XformPlaneModel}
    {rem : Nat} (hrem : 0 < rem) (pl : XformPlaneModel)
    (ha : xformInI64Range pl.a) (hb : xformInI64Range pl.b)
    (hc : xformInI64Range pl.c) (hd : xformInI64Range pl.d)
    (hsc : xformInI64Range pl.scale) (hi : pl.instanceId < 2 ^ 64)
    (hsf : pl.srcFaceId < 2 ^ 64) (hmir : pl.mirrorFlip < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (XformPlaneArrayAt base xs ⋆
      XformPlaneSlots (base + BitVec.ofNat 64 (64 * xs.length)) rem ⋆ R) m) :
    let p := base + BitVec.ofNat 64 (64 * xs.length)
    let m1 := storeMem m i64 p (BitVec.ofInt 64 pl.a)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 pl.b)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 pl.c)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 pl.d)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofInt 64 pl.scale)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 pl.instanceId)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 pl.srcFaceId)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 pl.mirrorFlip)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (XformPlaneArrayAt base (xs ++ [pl]) ⋆
      XformPlaneSlots (base + BitVec.ofNat 64 (64 * (xs.length + 1))) (rem - 1) ⋆ R) m8 := by
  dsimp only
  obtain ⟨k, hk⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
  rw [hk] at hm; simp only [XformPlaneSlots] at hm
  have hSl : (XformPlaneSlot (base + BitVec.ofNat 64 (64 * xs.length)) ⋆
      (XformPlaneArrayAt base xs ⋆
       XformPlaneSlots (base + BitVec.ofNat 64 (64 * xs.length) + 64#64) k ⋆ R)) m := by fperm hm
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hm8⟩ :=
    xformPlaneSlot_store pl ha hb hc hd hsc hi hsf hmir hSl
  refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ?_⟩
  rw [xformPlaneArrayAt_append]; simp only [XformPlaneArrayAt]
  have hPtr : base + BitVec.ofNat 64 (64 * xs.length) + 64#64 =
      base + BitVec.ofNat 64 (64 * (xs.length + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  have hkEq : rem - 1 = k := by omega
  rw [← hPtr, hkEq]; fperm hm8

private theorem inI64_of_coord {v : Int} (h : xformInCoordBound v) : xformInI64Range v := by
  unfold xformInCoordBound xformCoordBound at h; unfold xformInI64Range; omega

private theorem xformMat3InI64_of_bounded {M : XformMat3Model} (hB : M.Bounded)
    (hd : xformInI64Range M.detSign) (hp0 : xformInI64Range M.pad0)
    (hp1 : xformInI64Range M.pad1) : XformMat3InI64 M := by
  rcases hB with ⟨hs1, hs2, b0, b1, b2, b3, b4, b5, b6, b7, b8, bt0, bt1, bt2⟩
  exact ⟨inI64_of_coord b0, inI64_of_coord b1, inI64_of_coord b2,
    inI64_of_coord b3, inI64_of_coord b4, inI64_of_coord b5,
    inI64_of_coord b6, inI64_of_coord b7, inI64_of_coord b8,
    by unfold xformInI64Range xformCoordBound at *; omega,
    inI64_of_coord bt0, inI64_of_coord bt1, inI64_of_coord bt2, hd, hp0, hp1⟩

private theorem abs_mul_le_xp {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) : -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have h1 : 0 ≤ (A - a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (A + a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (A - a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (A + a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  grind

private theorem fail6_mat_post {P : Prop} {OkM : Mem 64 → Prop} {Q : Cont [i64]} {m : Mem 64}
    (hN : ¬ P)
    (hQ : XpHoldQ (∀ rc m', (rc = 1#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P) →
      (rc = 1#64 → OkM m') → (rc = 6#64 → m' = m) → Q (rc, ()) m')) :
    Q (6#64, ()) m :=
  hQ.val 6#64 m (Or.inr rfl) (fail6_iff_xp hN) (fun h => absurd h (by decide)) (fun _ => rfl)

private theorem fail6_app_post {P : Prop} {OkM : Mem 64 → Prop} {Q : Cont [i64]} {m : Mem 64}
    (hN : ¬ P)
    (hQ : XpHoldQ (∀ rc m', (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P) →
      (rc = 1#64 → OkM m') → (rc ≠ 1#64 → m' = m) → Q (rc, ()) m')) :
    Q (6#64, ()) m :=
  hQ.val 6#64 m (Or.inr (Or.inr rfl)) (fail6_iff_xp hN)
    (fun h => absurd h (by decide)) (fun _ => rfl)

private theorem fail5_app_post {P : Prop} {OkM : Mem 64 → Prop} {Q : Cont [i64]} {m : Mem 64}
    (hN : ¬ P)
    (hQ : XpHoldQ (∀ rc m', (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P) →
      (rc = 1#64 → OkM m') → (rc ≠ 1#64 → m' = m) → Q (rc, ()) m')) :
    Q (5#64, ()) m :=
  hQ.val 5#64 m (Or.inr (Or.inl rfl)) (fail5_iff_xp hN)
    (fun h => absurd h (by decide)) (fun _ => rfl)

private theorem fail6_wf_post {P : Prop} {Q : Cont [i64]} {m : Mem 64} (hN : ¬ P)
    (hQ : XpHoldQ (∀ rc, (rc = 1#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P) → Q (rc, ()) m)) :
    Q (6#64, ()) m :=
  hQ.val 6#64 (Or.inr rfl) (fail6_iff_xp hN)

private theorem bv64_dot3_add_toNat (x0 x1 x2 y0 y1 y2 : Int) :
    ((BitVec.ofInt 64 (x0 * y0 + x1 * y1 + x2 * y2)).toNat +
      BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 =
    ((BitVec.ofInt 64 x0).toNat * (BitVec.ofInt 64 y0).toNat +
      (BitVec.ofInt 64 x1).toNat * (BitVec.ofInt 64 y1).toNat +
      (BitVec.ofInt 64 x2).toNat * (BitVec.ofInt 64 y2).toNat +
      BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 := by
  simp only [← bv64_ofInt_add_xp, ← bv64_ofInt_mul_xp, BitVec.toNat_add, BitVec.toNat_mul,
    Nat.mod_add_mod, Nat.add_mod_mod]

private theorem bv64_tr4_add_toNat (x0 x1 x2 y0 y1 y2 z0 z1 : Int) :
    ((BitVec.ofInt 64 (x0 * y0 + x1 * y1 + x2 * y2 + z0 * z1)).toNat +
      BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 =
    ((BitVec.ofInt 64 x0).toNat * (BitVec.ofInt 64 y0).toNat +
      (BitVec.ofInt 64 x1).toNat * (BitVec.ofInt 64 y1).toNat +
      (BitVec.ofInt 64 x2).toNat * (BitVec.ofInt 64 y2).toNat +
      (BitVec.ofInt 64 z0).toNat * (BitVec.ofInt 64 z1).toNat +
      BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 := by
  simp only [← bv64_ofInt_add_xp, ← bv64_ofInt_mul_xp, BitVec.toNat_add, BitVec.toNat_mul,
    Nat.mod_add_mod, Nat.add_mod_mod]

private theorem det_ortho_of_eqs {M : XformMat3Model} (hMB : M.Bounded)
    (e00 : BitVec.ofInt 64 M.m00 * BitVec.ofInt 64 M.m00 +
      BitVec.ofInt 64 M.m10 * BitVec.ofInt 64 M.m10 +
      BitVec.ofInt 64 M.m20 * BitVec.ofInt 64 M.m20 =
      BitVec.ofInt 64 M.s * BitVec.ofInt 64 M.s)
    (e11 : BitVec.ofInt 64 M.m01 * BitVec.ofInt 64 M.m01 +
      BitVec.ofInt 64 M.m11 * BitVec.ofInt 64 M.m11 +
      BitVec.ofInt 64 M.m21 * BitVec.ofInt 64 M.m21 =
      BitVec.ofInt 64 M.s * BitVec.ofInt 64 M.s)
    (e22 : BitVec.ofInt 64 M.m02 * BitVec.ofInt 64 M.m02 +
      BitVec.ofInt 64 M.m12 * BitVec.ofInt 64 M.m12 +
      BitVec.ofInt 64 M.m22 * BitVec.ofInt 64 M.m22 =
      BitVec.ofInt 64 M.s * BitVec.ofInt 64 M.s)
    (e01 : BitVec.ofInt 64 M.m00 * BitVec.ofInt 64 M.m01 +
      BitVec.ofInt 64 M.m10 * BitVec.ofInt 64 M.m11 +
      BitVec.ofInt 64 M.m20 * BitVec.ofInt 64 M.m21 = 0#64)
    (e02 : BitVec.ofInt 64 M.m00 * BitVec.ofInt 64 M.m02 +
      BitVec.ofInt 64 M.m10 * BitVec.ofInt 64 M.m12 +
      BitVec.ofInt 64 M.m20 * BitVec.ofInt 64 M.m22 = 0#64)
    (e12 : BitVec.ofInt 64 M.m01 * BitVec.ofInt 64 M.m02 +
      BitVec.ofInt 64 M.m11 * BitVec.ofInt 64 M.m12 +
      BitVec.ofInt 64 M.m21 * BitVec.ofInt 64 M.m22 = 0#64) : M.OrthoCols := by
  rcases hMB with ⟨_, hs2, hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22, _, _, _⟩
  have hsB : xformInCoordBound M.s := ⟨by unfold xformCoordBound; omega, hs2⟩
  have hs2R : xformInI64Range (M.s * M.s) := by
    have := xform_coord_prod_bound hsB hsB; unfold xformInI64Range; omega
  have hDotR : ∀ {x0 x1 x2 y0 y1 y2 : Int},
      xformInCoordBound x0 → xformInCoordBound x1 → xformInCoordBound x2 →
      xformInCoordBound y0 → xformInCoordBound y1 → xformInCoordBound y2 →
      xformInI64Range (x0 * y0 + x1 * y1 + x2 * y2) := fun a0 a1 a2 b0 b1 b2 => by
    have := xform_dot3_bound a0 a1 a2 b0 b1 b2; unfold xformInI64Range; omega
  simp only [bv64_ofInt_mul_xp, bv64_ofInt_add_xp] at e00 e11 e22 e01 e02 e12
  exact ⟨(bv64_ofInt_eq_iff_xp (hDotR hm00 hm10 hm20 hm00 hm10 hm20) hs2R).mp e00,
    (bv64_ofInt_eq_iff_xp (hDotR hm01 hm11 hm21 hm01 hm11 hm21) hs2R).mp e11,
    (bv64_ofInt_eq_iff_xp (hDotR hm02 hm12 hm22 hm02 hm12 hm22) hs2R).mp e22,
    (bv64_ofInt_eq_zero_iff_xp (hDotR hm00 hm10 hm20 hm01 hm11 hm21)).mp e01,
    (bv64_ofInt_eq_zero_iff_xp (hDotR hm00 hm10 hm20 hm02 hm12 hm22)).mp e02,
    (bv64_ofInt_eq_zero_iff_xp (hDotR hm01 hm11 hm21 hm02 hm12 hm22)).mp e12⟩

private theorem det_eq_pos_of_bv {M : XformMat3Model} (hMB : M.Bounded)
    (e : BitVec.ofInt 64 M.m00 * (BitVec.ofInt 64 M.m11 * BitVec.ofInt 64 M.m22 -
        BitVec.ofInt 64 M.m12 * BitVec.ofInt 64 M.m21) -
        BitVec.ofInt 64 M.m01 * (BitVec.ofInt 64 M.m10 * BitVec.ofInt 64 M.m22 -
        BitVec.ofInt 64 M.m12 * BitVec.ofInt 64 M.m20) +
        BitVec.ofInt 64 M.m02 * (BitVec.ofInt 64 M.m10 * BitVec.ofInt 64 M.m21 -
        BitVec.ofInt 64 M.m11 * BitVec.ofInt 64 M.m20) =
        BitVec.ofInt 64 M.s * BitVec.ofInt 64 M.s * BitVec.ofInt 64 M.s) :
    M.detInt = M.s * M.s * M.s := by
  have hDetB := xform_mat_det_in_i64 hMB
  unfold XformMat3Model.detInt at hDetB ⊢
  simp only [bv64_ofInt_mul_xp, bv64_ofInt_sub_xp, bv64_ofInt_add_xp] at e
  exact (bv64_ofInt_eq_iff_xp (by unfold xformInI64Range; omega)
    (by unfold xformInI64Range; omega)).mp e

private theorem det_eq_neg_of_bv {M : XformMat3Model} (hMB : M.Bounded)
    (e : BitVec.ofInt 64 M.m00 * (BitVec.ofInt 64 M.m11 * BitVec.ofInt 64 M.m22 -
        BitVec.ofInt 64 M.m12 * BitVec.ofInt 64 M.m21) -
        BitVec.ofInt 64 M.m01 * (BitVec.ofInt 64 M.m10 * BitVec.ofInt 64 M.m22 -
        BitVec.ofInt 64 M.m12 * BitVec.ofInt 64 M.m20) +
        BitVec.ofInt 64 M.m02 * (BitVec.ofInt 64 M.m10 * BitVec.ofInt 64 M.m21 -
        BitVec.ofInt 64 M.m11 * BitVec.ofInt 64 M.m20) =
        0#64 - BitVec.ofInt 64 M.s * BitVec.ofInt 64 M.s * BitVec.ofInt 64 M.s) :
    M.detInt = -(M.s * M.s * M.s) := by
  have hDetB := xform_mat_det_in_i64 hMB
  unfold XformMat3Model.detInt at hDetB ⊢
  simp only [bv64_ofInt_mul_xp, bv64_ofInt_sub_xp, bv64_ofInt_add_xp,
    bv64_zero_sub_ofInt_xp] at e
  exact (bv64_ofInt_eq_iff_xp (by unfold xformInI64Range; omega)
    (by unfold xformInI64Range; omega)).mp e

private theorem det_ne_both_of_bv {M : XformMat3Model} (hMB : M.Bounded)
    (h1 : BitVec.ofInt 64 M.m00 * (BitVec.ofInt 64 M.m11 * BitVec.ofInt 64 M.m22 -
        BitVec.ofInt 64 M.m12 * BitVec.ofInt 64 M.m21) -
        BitVec.ofInt 64 M.m01 * (BitVec.ofInt 64 M.m10 * BitVec.ofInt 64 M.m22 -
        BitVec.ofInt 64 M.m12 * BitVec.ofInt 64 M.m20) +
        BitVec.ofInt 64 M.m02 * (BitVec.ofInt 64 M.m10 * BitVec.ofInt 64 M.m21 -
        BitVec.ofInt 64 M.m11 * BitVec.ofInt 64 M.m20) ≠
        BitVec.ofInt 64 M.s * BitVec.ofInt 64 M.s * BitVec.ofInt 64 M.s)
    (h2 : BitVec.ofInt 64 M.m00 * (BitVec.ofInt 64 M.m11 * BitVec.ofInt 64 M.m22 -
        BitVec.ofInt 64 M.m12 * BitVec.ofInt 64 M.m21) -
        BitVec.ofInt 64 M.m01 * (BitVec.ofInt 64 M.m10 * BitVec.ofInt 64 M.m22 -
        BitVec.ofInt 64 M.m12 * BitVec.ofInt 64 M.m20) +
        BitVec.ofInt 64 M.m02 * (BitVec.ofInt 64 M.m10 * BitVec.ofInt 64 M.m21 -
        BitVec.ofInt 64 M.m11 * BitVec.ofInt 64 M.m20) ≠
        0#64 - BitVec.ofInt 64 M.s * BitVec.ofInt 64 M.s * BitVec.ofInt 64 M.s) :
    ¬ XformOrthoOk M := by
  have hDetB := xform_mat_det_in_i64 hMB
  unfold XformMat3Model.detInt at hDetB
  simp only [bv64_ofInt_mul_xp, bv64_ofInt_sub_xp, bv64_ofInt_add_xp,
    bv64_zero_sub_ofInt_xp] at h1 h2
  rintro (hR | hM)
  · exact h1 ((bv64_ofInt_eq_iff_xp (by unfold xformInI64Range; omega)
      (by unfold xformInI64Range; omega)).mpr hR.2.2)
  · exact h2 ((bv64_ofInt_eq_iff_xp (by unfold xformInI64Range; omega)
      (by unfold xformInI64Range; omega)).mpr hM.2.2)

private theorem det_bounded_of_bvs {M : XformMat3Model}
    (hs1 : 1 ≤ M.s) (hs2 : M.s ≤ xformCoordBound)
    (h00 : xformInI64Range M.m00) (h01 : xformInI64Range M.m01) (h02 : xformInI64Range M.m02)
    (h10 : xformInI64Range M.m10) (h11 : xformInI64Range M.m11) (h12 : xformInI64Range M.m12)
    (h20 : xformInI64Range M.m20) (h21 : xformInI64Range M.m21) (h22 : xformInI64Range M.m22)
    (htx : xformInI64Range M.tx) (hty : xformInI64Range M.ty) (htz : xformInI64Range M.tz)
    (b00 : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 M.m00).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (b01 : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 M.m01).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (b02 : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 M.m02).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (b10 : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 M.m10).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (b11 : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 M.m11).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (b12 : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 M.m12).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (b20 : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 M.m20).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (b21 : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 M.m21).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (b22 : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 M.m22).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (btx : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 M.tx).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (bty : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 M.ty).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (btz : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 M.tz).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    M.Bounded :=
  ⟨hs1, hs2, bv64_coord_ok_xp h00 b00, bv64_coord_ok_xp h01 b01, bv64_coord_ok_xp h02 b02,
   bv64_coord_ok_xp h10 b10, bv64_coord_ok_xp h11 b11, bv64_coord_ok_xp h12 b12,
   bv64_coord_ok_xp h20 b20, bv64_coord_ok_xp h21 b21, bv64_coord_ok_xp h22 b22,
   bv64_coord_ok_xp htx btx, bv64_coord_ok_xp hty bty, bv64_coord_ok_xp htz btz⟩

private theorem det_col_sq_ne_not_ok {x0 x1 x2 s : Int}
    (hx0 : xformInCoordBound x0) (hx1 : xformInCoordBound x1) (hx2 : xformInCoordBound x2)
    (hs : xformInCoordBound s)
    (hne : BitVec.ofInt 64 x0 * BitVec.ofInt 64 x0 + BitVec.ofInt 64 x1 * BitVec.ofInt 64 x1 +
      BitVec.ofInt 64 x2 * BitVec.ofInt 64 x2 ≠ BitVec.ofInt 64 s * BitVec.ofInt 64 s)
    (heq : x0 * x0 + x1 * x1 + x2 * x2 = s * s) : False := by
  simp only [bv64_ofInt_mul_xp, bv64_ofInt_add_xp] at hne
  have h1 := xform_dot3_bound hx0 hx1 hx2 hx0 hx1 hx2
  have h2 := xform_coord_prod_bound hs hs
  exact hne ((bv64_ofInt_eq_iff_xp (by unfold xformInI64Range; omega)
    (by unfold xformInI64Range; omega)).mpr heq)

private theorem det_col_dot_ne_not_ok {x0 x1 x2 y0 y1 y2 : Int}
    (hx0 : xformInCoordBound x0) (hx1 : xformInCoordBound x1) (hx2 : xformInCoordBound x2)
    (hy0 : xformInCoordBound y0) (hy1 : xformInCoordBound y1) (hy2 : xformInCoordBound y2)
    (hne : BitVec.ofInt 64 x0 * BitVec.ofInt 64 y0 + BitVec.ofInt 64 x1 * BitVec.ofInt 64 y1 +
      BitVec.ofInt 64 x2 * BitVec.ofInt 64 y2 ≠ 0#64)
    (heq : x0 * y0 + x1 * y1 + x2 * y2 = 0) : False := by
  simp only [bv64_ofInt_mul_xp, bv64_ofInt_add_xp] at hne
  have h1 := xform_dot3_bound hx0 hx1 hx2 hy0 hy1 hy2
  exact hne ((bv64_ofInt_eq_zero_iff_xp (by unfold xformInI64Range; omega)).mpr heq)

/-! ## 2. `brep_xform_mat_det_sign_wp` & `brep_xform_check_ortho_mat_wp` -/

private theorem fail0_det_sign_post {M : XformMat3Model} (hNot : ¬ XformOrthoOk M)
    {Q : Cont [i64]} {m : Mem 64}
    (hQ : XpHoldQ (∀ rc : BitVec 64,
      (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
      (rc = 1#64 ↔ XformOrthoRigid M) →
      (rc = 2#64 ↔ XformOrthoMirror M) →
      (rc = 0#64 ↔ ¬ XformOrthoOk M) → Q (rc, ()) m)) :
    Q (0#64, ()) m :=
  hQ.val 0#64 (Or.inl rfl)
    ⟨fun h => absurd h (by decide), fun hr => False.elim (hNot (Or.inl hr))⟩
    ⟨fun h => absurd h (by decide), fun hm => False.elim (hNot (Or.inr hm))⟩
    ⟨fun _ => hNot, fun _ => rfl⟩

public theorem brep_xform_mat_det_sign_wp (Γ : Env) :
    ∀ xs m Q X, brepXformMatDetSignSpec xs m Q X →
      Func.wp Γ brep_xform_mat_det_sign.body xs m Q X := by
  dsimp [brep_xform_mat_det_sign]
  rintro ⟨matPtr, ⟨⟩⟩ m Q X ⟨M, hRo, hQ0⟩
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  rcases hRo with ⟨⟨h00, h01, h02, h10, h11, h12, h20, h21, h22, hsR, htx, hty, htz, _, _, _⟩,
    l00, l01, l02, l10, l11, l12, l20, l21, l22, ls, ltx, lty, ltz, _, _, _⟩
  have h1R : xformInI64Range 1 := by unfold xformInI64Range; omega
  have hMaxR : xformInI64Range 262144 := by unfold xformInI64Range; omega
  unfold Func.wp brep_xform_mat_det_sign_body
  sym =>
    fsteps_nogrp; ftactic => apply wp_load64_xp ls
    fsteps_nogrp
    · ftactic =>
        have hlt := (bv64_ofInt_slt_true_iff_xp hsR h1R).mp hc
        exact fail0_det_sign_post
          (fun hOk => by rcases hOk with h | h <;> (have := h.1.1; omega)) hQ
    · ftactic =>
        have hgt := (bv64_ofInt_slt_true_iff_xp hMaxR hsR).mp hc
        exact fail0_det_sign_post (fun hOk => by
          rcases hOk with h | h <;> (have := h.1.2.1; unfold xformCoordBound at this; omega)) hQ
    ftactic =>
      rename_i hSGe
      have hsGe1 := (bv64_ofInt_slt_false_iff_xp hsR h1R).mp hSGe
      have hsLeMax := (bv64_ofInt_slt_false_iff_xp hMaxR hsR).mp hc
      sym =>
        fsteps_nogrp; ftactic => apply wp_load64_m0 l00
        fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l01
        fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l02
        fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l10
        fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l11
        fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l12
        fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l20
        fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l21
        fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l22
        fsteps_nogrp; ftactic => apply wp_load64_xp ltx
        fsteps_nogrp; ftactic => apply wp_load64_xp lty
        fsteps_nogrp; ftactic => apply wp_load64_xp ltz
        fsteps_nogrp
        · ftactic => exact fail0_det_sign_post (fun h =>
            bv64_coord_fail_xp h00 hc (h.elim (·.1) (·.1)).2.2.1) hQ
        · ftactic => exact fail0_det_sign_post (fun h =>
            bv64_coord_fail_xp h01 hc (h.elim (·.1) (·.1)).2.2.2.1) hQ
        · ftactic => exact fail0_det_sign_post (fun h =>
            bv64_coord_fail_xp h02 hc (h.elim (·.1) (·.1)).2.2.2.2.1) hQ
        · ftactic => exact fail0_det_sign_post (fun h =>
            bv64_coord_fail_xp h10 hc (h.elim (·.1) (·.1)).2.2.2.2.2.1) hQ
        · ftactic => exact fail0_det_sign_post (fun h =>
            bv64_coord_fail_xp h11 hc (h.elim (·.1) (·.1)).2.2.2.2.2.2.1) hQ
        · ftactic => exact fail0_det_sign_post (fun h =>
            bv64_coord_fail_xp h12 hc (h.elim (·.1) (·.1)).2.2.2.2.2.2.2.1) hQ
        · ftactic => exact fail0_det_sign_post (fun h =>
            bv64_coord_fail_xp h20 hc (h.elim (·.1) (·.1)).2.2.2.2.2.2.2.2.1) hQ
        · ftactic => exact fail0_det_sign_post (fun h =>
            bv64_coord_fail_xp h21 hc (h.elim (·.1) (·.1)).2.2.2.2.2.2.2.2.2.1) hQ
        · ftactic => exact fail0_det_sign_post (fun h =>
            bv64_coord_fail_xp h22 hc (h.elim (·.1) (·.1)).2.2.2.2.2.2.2.2.2.2.1) hQ
        · ftactic => exact fail0_det_sign_post (fun h =>
            bv64_coord_fail_xp htx hc (h.elim (·.1) (·.1)).2.2.2.2.2.2.2.2.2.2.2.1) hQ
        · ftactic => exact fail0_det_sign_post (fun h =>
            bv64_coord_fail_xp hty hc (h.elim (·.1) (·.1)).2.2.2.2.2.2.2.2.2.2.2.2.1) hQ
        · ftactic =>
            exact fail0_det_sign_post (fun h =>
              bv64_coord_fail_xp htz hc (h.elim (·.1) (·.1)).2.2.2.2.2.2.2.2.2.2.2.2.2) hQ
        · ftactic =>
            exact fail0_det_sign_post (fun hOk => by
              have hB := hOk.elim (·.1) (·.1); have hO := hOk.elim (·.2.1) (·.2.1)
              have hsB : xformInCoordBound M.s := ⟨by unfold xformCoordBound; omega, hB.2.1⟩
              exact det_col_sq_ne_not_ok hB.2.2.1 hB.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.1
                hsB hc hO.1) hQ
        · ftactic =>
            exact fail0_det_sign_post (fun hOk => by
              have hB := hOk.elim (·.1) (·.1); have hO := hOk.elim (·.2.1) (·.2.1)
              have hsB : xformInCoordBound M.s := ⟨by unfold xformCoordBound; omega, hB.2.1⟩
              exact det_col_sq_ne_not_ok hB.2.2.2.1 hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.1
                hsB hc hO.2.1) hQ
        · ftactic =>
            exact fail0_det_sign_post (fun hOk => by
              have hB := hOk.elim (·.1) (·.1); have hO := hOk.elim (·.2.1) (·.2.1)
              have hsB : xformInCoordBound M.s := ⟨by unfold xformCoordBound; omega, hB.2.1⟩
              exact det_col_sq_ne_not_ok hB.2.2.2.2.1 hB.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.2.1
                hsB hc hO.2.2.1) hQ
        · ftactic =>
            exact fail0_det_sign_post (fun hOk => by
              have hB := hOk.elim (·.1) (·.1); have hO := hOk.elim (·.2.1) (·.2.1)
              exact det_col_dot_ne_not_ok hB.2.2.1 hB.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.1
                hB.2.2.2.1 hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.1 hc hO.2.2.2.1) hQ
        · ftactic =>
            exact fail0_det_sign_post (fun hOk => by
              have hB := hOk.elim (·.1) (·.1); have hO := hOk.elim (·.2.1) (·.2.1)
              exact det_col_dot_ne_not_ok hB.2.2.1 hB.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.1
                hB.2.2.2.2.1 hB.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.2.1 hc hO.2.2.2.2.1) hQ
        · ftactic =>
            exact fail0_det_sign_post (fun hOk => by
              have hB := hOk.elim (·.1) (·.1); have hO := hOk.elim (·.2.1) (·.2.1)
              exact det_col_dot_ne_not_ok hB.2.2.2.1 hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.1
                hB.2.2.2.2.1 hB.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.2.1 hc hO.2.2.2.2.2) hQ
        · ftactic =>
            rename_i b00 b01 b02 b10 b11 b12 b20 b21 b22 btx bty btz e00 e11 e22 e01 e02 e12
            have hMB := det_bounded_of_bvs hsGe1 hsLeMax h00 h01 h02 h10 h11 h12 h20 h21 h22
              htx hty htz b00 b01 b02 b10 b11 b12 b20 b21 b22 btx bty btz
            have hRig : XformOrthoRigid M :=
              ⟨hMB, det_ortho_of_eqs hMB e00 e11 e22 e01 e02 e12, det_eq_pos_of_bv hMB hc⟩
            have hNM := fun hM => xform_ortho_rigid_mirror_disjoint ⟨hRig, hM⟩
            exact hQ.val 1#64 (Or.inr (Or.inl rfl)) ⟨fun _ => hRig, fun _ => rfl⟩
              ⟨fun h => absurd h (by decide), fun hM => False.elim (hNM hM)⟩
              ⟨fun h => absurd h (by decide), fun hn => False.elim (hn (Or.inl hRig))⟩
        · ftactic =>
            rename_i b00 b01 b02 b10 b11 b12 b20 b21 b22 btx bty btz e00 e11 e22 e01 e02 e12 _
            have hMB := det_bounded_of_bvs hsGe1 hsLeMax h00 h01 h02 h10 h11 h12 h20 h21 h22
              htx hty htz b00 b01 b02 b10 b11 b12 b20 b21 b22 btx bty btz
            have hMir : XformOrthoMirror M :=
              ⟨hMB, det_ortho_of_eqs hMB e00 e11 e22 e01 e02 e12, det_eq_neg_of_bv hMB hc⟩
            have hNR := fun hR => xform_ortho_rigid_mirror_disjoint ⟨hR, hMir⟩
            exact hQ.val 2#64 (Or.inr (Or.inr rfl))
              ⟨fun h => absurd h (by decide), fun hR => False.elim (hNR hR)⟩
              ⟨fun _ => hMir, fun _ => rfl⟩
              ⟨fun h => absurd h (by decide), fun hn => False.elim (hn (Or.inr hMir))⟩
        · ftactic =>
            rename_i b00 b01 b02 b10 b11 b12 b20 b21 b22 btx bty btz _ _ _ _ _ _ hPos
            have hMB := det_bounded_of_bvs hsGe1 hsLeMax h00 h01 h02 h10 h11 h12 h20 h21 h22
              htx hty htz b00 b01 b02 b10 b11 b12 b20 b21 b22 btx bty btz
            exact fail0_det_sign_post (det_ne_both_of_bv hMB hPos hc) hQ

public theorem brep_xform_check_ortho_mat_wp (Γ : Env)
    (hDet : Γ.Has "brep_xform_mat_det_sign" brepXformMatDetSignSpec) :
    ∀ xs m Q X, brepXformCheckOrthoMatSpec xs m Q X →
      Func.wp Γ brep_xform_check_ortho_mat.body xs m Q X := by
  dsimp [brep_xform_check_ortho_mat]
  rintro ⟨matPtr, detPtr, ⟨⟩⟩ m Q X ⟨mat, oldDet, R, hm, hRoR, hQ0⟩
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRo : XformMat3RoAt matPtr mat m := xformMat3RoAt_frame hm hRoR
  unfold Func.wp brep_xform_check_ortho_mat_body
  apply wp_call_of_spec; apply hDet
  dsimp only [vals, Arg.val, brepXformMatDetSignSpec]
  refine ⟨mat, hRo, ?_⟩
  intro kind hK hRig hMir hNot
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hEq1 : kind = 1#64 := by assumption
        have hR : XformOrthoRigid mat := hRig.mp hEq1
        have hNM := fun hM => xform_ortho_rigid_mirror_disjoint ⟨hR, hM⟩
        exact hQ.val 1#64 1 _ (Or.inl rfl) ⟨fun _ => Or.inl hR, fun _ => rfl⟩
          (fun _ => rfl) (fun hM => False.elim (hNM hM))
          (fun hn => False.elim (hn (Or.inl hR))) (by fperm)
    · ftactic =>
        have hEq2 : kind = 2#64 := by assumption
        have hM : XformOrthoMirror mat := hMir.mp hEq2
        have hNR := fun hR => xform_ortho_rigid_mirror_disjoint ⟨hR, hM⟩
        have hNeg1 : (0#64 : BitVec 64) - 1#64 = BitVec.ofInt 64 (-1) := by decide
        exact hQ.val 1#64 (-1) _ (Or.inl rfl) ⟨fun _ => Or.inr hM, fun _ => rfl⟩
          (fun hR => False.elim (hNR hR)) (fun _ => rfl)
          (fun hn => False.elim (hn (Or.inr hM))) (by rw [← hNeg1]; fperm)
    · ftactic =>
        have hNe1 : kind ≠ 1#64 := by assumption
        have hNe2 : kind ≠ 2#64 := by assumption
        have h0 : kind = 0#64 := by rcases hK with rfl | rfl | rfl <;> simp_all
        have hN : ¬ XformOrthoOk mat := hNot.mp h0
        exact hQ.val 6#64 0 _ (Or.inr rfl) (fail6_iff_xp hN)
          (fun hR => False.elim (hN (Or.inl hR))) (fun hM => False.elim (hN (Or.inr hM)))
          (fun _ => rfl) (by fperm)

/-! ## 3. Cayley, Quaternion, Mirror, & Compose WP Proofs -/

private theorem cayley_rot_z_txy_inI64 {p q cx cy cz : Int}
    (hp : -256 ≤ p ∧ p ≤ 256) (hq1 : 1 ≤ q) (hq2 : q ≤ 256)
    (hcx : xformInCoordBound cx) (hcy : xformInCoordBound cy) :
    xformInI64Range (xformMakeCayleyRotZ p q cx cy cz).tx ∧
    xformInI64Range (xformMakeCayleyRotZ p q cx cy cz).ty := by
  have hpp := abs_mul_le_xp (A := 256) (B := 256) hp hp
  have hqq := abs_mul_le_xp (A := 256) (B := 256) ⟨by omega, hq2⟩ ⟨by omega, hq2⟩
  have hpq := abs_mul_le_xp (A := 256) (B := 256) hp ⟨by omega, hq2⟩
  have h2pq : -(131072 : Int) ≤ 2 * p * q ∧ 2 * p * q ≤ 131072 := by rw [Int.mul_assoc]; omega
  have hsC : xformInCoordBound (p * p + q * q) := by unfold xformInCoordBound xformCoordBound; omega
  have hcnC : xformInCoordBound (q * q - p * p) := by
    unfold xformInCoordBound xformCoordBound; omega
  have hsnC : xformInCoordBound (2 * p * q) := by unfold xformInCoordBound xformCoordBound; omega
  have h1 := xform_coord_prod_bound hsC hcx; have h2 := xform_coord_prod_bound hcnC hcx
  have h3 := xform_coord_prod_bound hsnC hcy; have h4 := xform_coord_prod_bound hsC hcy
  have h5 := xform_coord_prod_bound hsnC hcx; have h6 := xform_coord_prod_bound hcnC hcy
  unfold xformMakeCayleyRotZ xformInI64Range; dsimp only; constructor <;> constructor <;> omega

public theorem brep_xform_make_cayley_rot_z_wp (Γ : Env) :
    ∀ xs m Q X, brepXformMakeCayleyRotZSpec xs m Q X →
      Func.wp Γ brep_xform_make_cayley_rot_z.body xs m Q X := by
  dsimp [brep_xform_make_cayley_rot_z]
  rintro ⟨pBv, qBv, cxBv, cyBv, czBv, outPtr, ⟨⟩⟩ m Q X ⟨R, hm, hQ0⟩
  dsimp only at hQ0
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hqR := bv64_toInt_inRange_xp qBv
  have h1R : xformInI64Range 1 := by unfold xformInI64Range; omega
  have h256R : xformInI64Range 256 := by unfold xformInI64Range; omega
  have hTxBv : (pBv * pBv + qBv * qBv) * cxBv - ((qBv * qBv - pBv * pBv) * cxBv -
      (2 : BitVec 64) * pBv * qBv * cyBv) =
      BitVec.ofInt 64 (xformMakeCayleyRotZ pBv.toInt qBv.toInt cxBv.toInt cyBv.toInt
        czBv.toInt).tx := by
    have h : (BitVec.ofInt 64 pBv.toInt * BitVec.ofInt 64 pBv.toInt +
        BitVec.ofInt 64 qBv.toInt * BitVec.ofInt 64 qBv.toInt) * BitVec.ofInt 64 cxBv.toInt -
        ((BitVec.ofInt 64 qBv.toInt * BitVec.ofInt 64 qBv.toInt -
          BitVec.ofInt 64 pBv.toInt * BitVec.ofInt 64 pBv.toInt) * BitVec.ofInt 64 cxBv.toInt -
          (2 : BitVec 64) * BitVec.ofInt 64 pBv.toInt * BitVec.ofInt 64 qBv.toInt *
          BitVec.ofInt 64 cyBv.toInt) =
        BitVec.ofInt 64 (xformMakeCayleyRotZ pBv.toInt qBv.toInt cxBv.toInt cyBv.toInt
          czBv.toInt).tx := by
      simp only [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
        bv64_ofInt_mul_xp, bv64_ofInt_add_xp, bv64_ofInt_sub_xp]; rfl
    rwa [BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.ofInt_toInt] at h
  have hTyBv : (pBv * pBv + qBv * qBv) * cyBv - ((2 : BitVec 64) * pBv * qBv * cxBv +
      (qBv * qBv - pBv * pBv) * cyBv) =
      BitVec.ofInt 64 (xformMakeCayleyRotZ pBv.toInt qBv.toInt cxBv.toInt cyBv.toInt
        czBv.toInt).ty := by
    have h : (BitVec.ofInt 64 pBv.toInt * BitVec.ofInt 64 pBv.toInt +
        BitVec.ofInt 64 qBv.toInt * BitVec.ofInt 64 qBv.toInt) * BitVec.ofInt 64 cyBv.toInt -
        ((2 : BitVec 64) * BitVec.ofInt 64 pBv.toInt * BitVec.ofInt 64 qBv.toInt *
          BitVec.ofInt 64 cxBv.toInt +
          (BitVec.ofInt 64 qBv.toInt * BitVec.ofInt 64 qBv.toInt -
            BitVec.ofInt 64 pBv.toInt * BitVec.ofInt 64 pBv.toInt) *
          BitVec.ofInt 64 cyBv.toInt) =
        BitVec.ofInt 64 (xformMakeCayleyRotZ pBv.toInt qBv.toInt cxBv.toInt cyBv.toInt
          czBv.toInt).ty := by
      simp only [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
        bv64_ofInt_mul_xp, bv64_ofInt_add_xp, bv64_ofInt_sub_xp]; rfl
    rwa [BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.ofInt_toInt] at h
  unfold Func.wp brep_xform_make_cayley_rot_z_body
  sym =>
    fsteps_nogrp
    · ftactic => exact fail6_mat_post (fun hv => bv64_bv_cayley_fail_xp hc ⟨hv.1, hv.2.1⟩) hQ
    · ftactic =>
        have hlt : qBv.toInt < 1 := (bv64_ofInt_slt_true_iff_xp hqR h1R).mp
          (by rw [BitVec.ofInt_toInt]; exact hc)
        exact fail6_mat_post (fun hv => by have := hv.2.2.1; omega) hQ
    · ftactic =>
        have hgt : 256 < qBv.toInt := (bv64_ofInt_slt_true_iff_xp h256R hqR).mp
          (by rw [BitVec.ofInt_toInt]; exact hc)
        exact fail6_mat_post (fun hv => by
          have := hv.2.2.2.1; unfold xformCayleyBound at this; omega) hQ
    · ftactic => exact fail6_mat_post (fun hv => bv64_bv_coord_fail_xp hc hv.2.2.2.2.1) hQ
    · ftactic => exact fail6_mat_post (fun hv => bv64_bv_coord_fail_xp hc hv.2.2.2.2.2.1) hQ
    · ftactic => exact fail6_mat_post (fun hv => bv64_bv_coord_fail_xp hc hv.2.2.2.2.2.2.1) hQ
    · ftactic =>
        have hBad : BitVec.toNat (524288 : BitVec 64) <
            ((BitVec.ofInt 64 (xformMakeCayleyRotZ pBv.toInt qBv.toInt cxBv.toInt cyBv.toInt
              czBv.toInt).tx).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 := by
          rw [← hTxBv]
          simpa only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul,
            Nat.mod_add_mod, Nat.add_mod_mod] using hc
        exact fail6_mat_post (fun hv => by
          have ⟨htxR, _⟩ := cayley_rot_z_txy_inI64 (cz := czBv.toInt) ⟨hv.1, hv.2.1⟩ hv.2.2.1
            hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.1
          exact bv64_coord_fail_xp htxR hBad hv.2.2.2.2.2.2.2.1) hQ
    · ftactic =>
        have hBad : BitVec.toNat (524288 : BitVec 64) <
            ((BitVec.ofInt 64 (xformMakeCayleyRotZ pBv.toInt qBv.toInt cxBv.toInt cyBv.toInt
              czBv.toInt).ty).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 := by
          rw [← hTyBv]
          simpa only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul,
            Nat.mod_add_mod, Nat.add_mod_mod] using hc
        exact fail6_mat_post (fun hv => by
          have ⟨_, htyR⟩ := cayley_rot_z_txy_inI64 (cz := czBv.toInt) ⟨hv.1, hv.2.1⟩ hv.2.2.1
            hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.1
          exact bv64_coord_fail_xp htyR hBad hv.2.2.2.2.2.2.2.2) hQ
    ftactic =>
      rename_i hPOk hQGe hQLe hCxOk hCyOk hCzOk hTxOk
      have hpB := bv64_bv_cayley_ok_xp hPOk
      have hqGe1 : 1 ≤ qBv.toInt := (bv64_ofInt_slt_false_iff_xp hqR h1R).mp
        (by rw [BitVec.ofInt_toInt]; exact hQGe)
      have hqLe256 : qBv.toInt ≤ 256 := (bv64_ofInt_slt_false_iff_xp h256R hqR).mp
        (by rw [BitVec.ofInt_toInt]; exact hQLe)
      have hcxB := bv64_bv_coord_ok_xp hCxOk; have hcyB := bv64_bv_coord_ok_xp hCyOk
      have hczB := bv64_bv_coord_ok_xp hCzOk
      have ⟨htxR, htyR⟩ := cayley_rot_z_txy_inI64 (cz := czBv.toInt) hpB hqGe1 hqLe256 hcxB hcyB
      have hTxOk' : ¬ BitVec.toNat (524288 : BitVec 64) <
          ((BitVec.ofInt 64 (xformMakeCayleyRotZ pBv.toInt qBv.toInt cxBv.toInt cyBv.toInt
            czBv.toInt).tx).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 := by
        rw [← hTxBv]
        simpa only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul,
          Nat.mod_add_mod, Nat.add_mod_mod] using hTxOk
      have hTyOk' : ¬ BitVec.toNat (524288 : BitVec 64) <
          ((BitVec.ofInt 64 (xformMakeCayleyRotZ pBv.toInt qBv.toInt cxBv.toInt cyBv.toInt
            czBv.toInt).ty).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 := by
        rw [← hTyBv]
        simpa only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul,
          Nat.mod_add_mod, Nat.add_mod_mod] using hc
      have hValid : XformCayleyRotZValid pBv.toInt qBv.toInt cxBv.toInt cyBv.toInt czBv.toInt :=
        ⟨hpB.1, hpB.2, hqGe1, hqLe256, hcxB, hcyB, hczB,
         bv64_coord_ok_xp htxR hTxOk', bv64_coord_ok_xp htyR hTyOk'⟩
      have hIn := xformMat3InI64_of_bounded (xform_cayley_rot_z_ortho hValid).1.1
        (by dsimp [xformMakeCayleyRotZ]; unfold xformInI64Range; omega)
        (by dsimp [xformMakeCayleyRotZ]; unfold xformInI64Range; omega)
        (by dsimp [xformMakeCayleyRotZ]; unfold xformInI64Range; omega)
      obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13,
        ok14, ok15, hm'⟩ := xformMat3Slot_store
          (xformMakeCayleyRotZ pBv.toInt qBv.toInt cxBv.toInt cyBv.toInt czBv.toInt) hIn hm
      have h0eq : (0 : BitVec 64) = 0#64 := rfl
      have hCnEq : qBv * qBv - pBv * pBv =
          BitVec.ofInt 64 (qBv.toInt * qBv.toInt - pBv.toInt * pBv.toInt) := by
        simp only [← bv64_ofInt_sub_xp, ← bv64_ofInt_mul_xp, BitVec.ofInt_toInt]
      have hSnEq : (2 : BitVec 64) * pBv * qBv =
          BitVec.ofInt 64 (2 * pBv.toInt * qBv.toInt) := by
        simp only [← bv64_ofInt_mul_xp, BitVec.ofInt_toInt]; rfl
      have hSEq : pBv * pBv + qBv * qBv =
          BitVec.ofInt 64 (pBv.toInt * pBv.toInt + qBv.toInt * qBv.toInt) := by
        simp only [← bv64_ofInt_add_xp, ← bv64_ofInt_mul_xp, BitVec.ofInt_toInt]
      sym =>
        fsteps_nogrp; ftactic => apply wp_store64_m0_eq hCnEq ok0
        fsteps_nogrp; ftactic =>
          apply wp_store64_mk_eq (by rw [hSnEq, h0eq, bv64_zero_sub_ofInt_xp]) (by decide) ok1
        fsteps_nogrp; ftactic => apply wp_store64_mk (by decide) ok2
        fsteps_nogrp; ftactic => apply wp_store64_mk_eq hSnEq (by decide) ok3
        fsteps_nogrp; ftactic => apply wp_store64_mk_eq hCnEq (by decide) ok4
        fsteps_nogrp; ftactic => apply wp_store64_mk (by decide) ok5
        fsteps_nogrp; ftactic => apply wp_store64_mk (by decide) ok6
        fsteps_nogrp; ftactic => apply wp_store64_mk (by decide) ok7
        fsteps_nogrp; ftactic => apply wp_store64_mk_eq hSEq (by decide) ok8
        fsteps_nogrp; ftactic => apply wp_store64_xp_eq hSEq ok9
        fsteps_nogrp; ftactic => apply wp_store64_xp_eq hTxBv ok10
        fsteps_nogrp; ftactic => apply wp_store64_xp_eq hTyBv ok11
        fsteps_nogrp; ftactic => apply wp_store64_xp ok12
        fsteps_nogrp; ftactic => apply wp_store64_xp ok13
        fsteps_nogrp; ftactic => apply wp_store64_xp ok14
        fsteps_nogrp; ftactic => apply wp_store64_xp ok15
        fsteps_nogrp
        ftactic =>
          exact hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => hValid, fun _ => rfl⟩
            (fun _ => hm') (fun h => absurd h (by decide))

public theorem brep_xform_make_cayley_quat_wp (Γ : Env) :
    ∀ xs m Q X, brepXformMakeCayleyQuatSpec xs m Q X →
      Func.wp Γ brep_xform_make_cayley_quat.body xs m Q X := by
  dsimp [brep_xform_make_cayley_quat]
  rintro ⟨wBv, xBv, yBv, zBv, outPtr, ⟨⟩⟩ m Q X ⟨R, hm, hQ0⟩
  dsimp only at hQ0
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have h0R : xformInI64Range 0 := by unfold xformInI64Range; omega
  have hSBv : wBv * wBv + xBv * xBv + yBv * yBv + zBv * zBv =
      BitVec.ofInt 64 (wBv.toInt * wBv.toInt + xBv.toInt * xBv.toInt +
        yBv.toInt * yBv.toInt + zBv.toInt * zBv.toInt) := by
    simp only [← bv64_ofInt_add_xp, ← bv64_ofInt_mul_xp, BitVec.ofInt_toInt]
  unfold Func.wp brep_xform_make_cayley_quat_body
  sym =>
    fsteps_nogrp
    · ftactic => exact fail6_mat_post (fun hv => bv64_bv_quat_fail_xp hc ⟨hv.1, hv.2.1⟩) hQ
    · ftactic => exact fail6_mat_post (fun hv => bv64_bv_quat_fail_xp hc ⟨hv.2.2.1, hv.2.2.2.1⟩) hQ
    · ftactic =>
        exact fail6_mat_post (fun hv => bv64_bv_quat_fail_xp hc ⟨hv.2.2.2.2.1, hv.2.2.2.2.2.1⟩) hQ
    · ftactic =>
        exact fail6_mat_post
          (fun hv => bv64_bv_quat_fail_xp hc ⟨hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1⟩) hQ
    · ftactic =>
        rw [hSBv] at hc
        exact fail6_mat_post (fun hv => by
          have hww := abs_mul_le_xp (A := 128) (B := 128) ⟨hv.1, hv.2.1⟩ ⟨hv.1, hv.2.1⟩
          have hxx := abs_mul_le_xp (A := 128) (B := 128) ⟨hv.2.2.1, hv.2.2.2.1⟩
            ⟨hv.2.2.1, hv.2.2.2.1⟩
          have hyy := abs_mul_le_xp (A := 128) (B := 128) ⟨hv.2.2.2.2.1, hv.2.2.2.2.2.1⟩
            ⟨hv.2.2.2.2.1, hv.2.2.2.2.2.1⟩
          have hzz := abs_mul_le_xp (A := 128) (B := 128) ⟨hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1⟩
            ⟨hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1⟩
          have hsR : xformInI64Range (wBv.toInt * wBv.toInt + xBv.toInt * xBv.toInt +
              yBv.toInt * yBv.toInt + zBv.toInt * zBv.toInt) := by unfold xformInI64Range; omega
          have hle := (bv64_ofInt_sle_true_iff_xp hsR h0R).mp hc
          have := hv.2.2.2.2.2.2.2.2; omega) hQ
    ftactic =>
      rename_i hWOk hXOk hYOk hZOk
      have hwB := bv64_bv_quat_ok_xp hWOk; have hxB := bv64_bv_quat_ok_xp hXOk
      have hyB := bv64_bv_quat_ok_xp hYOk; have hzB := bv64_bv_quat_ok_xp hZOk
      have hww := abs_mul_le_xp (A := 128) (B := 128) hwB hwB
      have hxx := abs_mul_le_xp (A := 128) (B := 128) hxB hxB
      have hyy := abs_mul_le_xp (A := 128) (B := 128) hyB hyB
      have hzz := abs_mul_le_xp (A := 128) (B := 128) hzB hzB
      have hsR : xformInI64Range
          (wBv.toInt * wBv.toInt + xBv.toInt * xBv.toInt +
            yBv.toInt * yBv.toInt + zBv.toInt * zBv.toInt) := by unfold xformInI64Range; omega
      rw [hSBv] at hc
      have hValid : XformCayleyQuatValid wBv.toInt xBv.toInt yBv.toInt zBv.toInt :=
        ⟨hwB.1, hwB.2, hxB.1, hxB.2, hyB.1, hyB.2, hzB.1, hzB.2,
         (bv64_ofInt_sle_false_iff_xp hsR h0R).mp hc⟩
      have hIn := xformMat3InI64_of_bounded (xform_cayley_quat_ortho hValid).1.1
        (by dsimp [xformMakeCayleyQuat]; unfold xformInI64Range; omega)
        (by dsimp [xformMakeCayleyQuat]; unfold xformInI64Range; omega)
        (by dsimp [xformMakeCayleyQuat]; unfold xformInI64Range; omega)
      obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13,
        ok14, ok15, hm'⟩ :=
          xformMat3Slot_store (xformMakeCayleyQuat wBv.toInt xBv.toInt yBv.toInt zBv.toInt) hIn hm
      have hQuatDiag : ∀ (a b c d : BitVec 64),
          a * a + b * b - c * c - d * d =
            BitVec.ofInt 64 (a.toInt * a.toInt + b.toInt * b.toInt -
              c.toInt * c.toInt - d.toInt * d.toInt) := by
        intro a b c d
        simp only [← bv64_ofInt_sub_xp, ← bv64_ofInt_add_xp, ← bv64_ofInt_mul_xp,
          BitVec.ofInt_toInt]
      have hQuatD2 : ∀ (a b c d : BitVec 64),
          a * a - b * b + c * c - d * d =
            BitVec.ofInt 64 (a.toInt * a.toInt - b.toInt * b.toInt +
              c.toInt * c.toInt - d.toInt * d.toInt) := by
        intro a b c d
        simp only [← bv64_ofInt_sub_xp, ← bv64_ofInt_add_xp, ← bv64_ofInt_mul_xp,
          BitVec.ofInt_toInt]
      have hQuatD3 : ∀ (a b c d : BitVec 64),
          a * a - b * b - c * c + d * d =
            BitVec.ofInt 64 (a.toInt * a.toInt - b.toInt * b.toInt -
              c.toInt * c.toInt + d.toInt * d.toInt) := by
        intro a b c d
        simp only [← bv64_ofInt_sub_xp, ← bv64_ofInt_add_xp, ← bv64_ofInt_mul_xp,
          BitVec.ofInt_toInt]
      have hQuatSub : ∀ (a b c d : BitVec 64),
          (2 : BitVec 64) * (a * b - c * d) =
            BitVec.ofInt 64 (2 * (a.toInt * b.toInt - c.toInt * d.toInt)) := by
        intro a b c d
        simp only [← bv64_ofInt_sub_xp, ← bv64_ofInt_mul_xp, BitVec.ofInt_toInt]; rfl
      have hQuatAdd : ∀ (a b c d : BitVec 64),
          (2 : BitVec 64) * (a * b + c * d) =
            BitVec.ofInt 64 (2 * (a.toInt * b.toInt + c.toInt * d.toInt)) := by
        intro a b c d
        simp only [← bv64_ofInt_add_xp, ← bv64_ofInt_mul_xp, BitVec.ofInt_toInt]; rfl
      sym =>
        fsteps_nogrp; ftactic => apply wp_store64_m0_eq (hQuatDiag wBv xBv yBv zBv) ok0
        fsteps_nogrp; ftactic =>
          apply wp_store64_mk_eq (hQuatSub xBv yBv wBv zBv) (by decide) ok1
        fsteps_nogrp; ftactic =>
          apply wp_store64_mk_eq (hQuatAdd xBv zBv wBv yBv) (by decide) ok2
        fsteps_nogrp; ftactic =>
          apply wp_store64_mk_eq (hQuatAdd xBv yBv wBv zBv) (by decide) ok3
        fsteps_nogrp; ftactic =>
          apply wp_store64_mk_eq (hQuatD2 wBv xBv yBv zBv) (by decide) ok4
        fsteps_nogrp; ftactic =>
          apply wp_store64_mk_eq (hQuatSub yBv zBv wBv xBv) (by decide) ok5
        fsteps_nogrp; ftactic =>
          apply wp_store64_mk_eq (hQuatSub xBv zBv wBv yBv) (by decide) ok6
        fsteps_nogrp; ftactic =>
          apply wp_store64_mk_eq (hQuatAdd yBv zBv wBv xBv) (by decide) ok7
        fsteps_nogrp; ftactic =>
          apply wp_store64_mk_eq (hQuatD3 wBv xBv yBv zBv) (by decide) ok8
        fsteps_nogrp; ftactic => apply wp_store64_xp_eq hSBv ok9
        fsteps_nogrp; ftactic => apply wp_store64_xp ok10
        fsteps_nogrp; ftactic => apply wp_store64_xp ok11
        fsteps_nogrp; ftactic => apply wp_store64_xp ok12
        fsteps_nogrp; ftactic => apply wp_store64_xp ok13
        fsteps_nogrp; ftactic => apply wp_store64_xp ok14
        fsteps_nogrp; ftactic => apply wp_store64_xp ok15
        fsteps_nogrp
        ftactic =>
          exact hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => hValid, fun _ => rfl⟩
            (fun _ => hm') (fun h => absurd h (by decide))

private theorem bv64_mul2_add_toNat (a b : BitVec 64) :
    ((BitVec.ofInt 64 (2 * a.toInt * b.toInt)).toNat + BitVec.toNat (262144 : BitVec 64)) %
      2 ^ 64 =
    (a.toNat * b.toNat + a.toNat * b.toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 := by
  have h : BitVec.ofInt 64 (2 * a.toInt * b.toInt) = a * b + a * b := by
    have h2 : 2 * a.toInt * b.toInt = a.toInt * b.toInt + a.toInt * b.toInt := by
      rw [Int.mul_assoc]; omega
    rw [h2]; simp only [← bv64_ofInt_add_xp, ← bv64_ofInt_mul_xp, BitVec.ofInt_toInt]
  rw [h]; simp only [BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem mirror_n2_inI64 {nx ny nz : Int}
    (hx : -xformCayleyBound ≤ nx ∧ nx ≤ xformCayleyBound)
    (hy : -xformCayleyBound ≤ ny ∧ ny ≤ xformCayleyBound)
    (hz : -xformCayleyBound ≤ nz ∧ nz ≤ xformCayleyBound) :
    xformInI64Range (nx * nx + ny * ny + nz * nz) := by
  have hxx := abs_mul_le_xp (A := 256) (B := 256) hx hx
  have hyy := abs_mul_le_xp (A := 256) (B := 256) hy hy
  have hzz := abs_mul_le_xp (A := 256) (B := 256) hz hz
  unfold xformInI64Range; omega

private theorem mirror_t_inI64 {d n : Int} (hd : xformInCoordBound d)
    (hn : -xformCayleyBound ≤ n ∧ n ≤ xformCayleyBound) :
    xformInI64Range (2 * d * n) := by
  have hdn := abs_mul_le_xp (A := 262144) (B := 256) hd hn
  unfold xformInI64Range; rw [Int.mul_assoc]; omega

private theorem bv64_zero_eq_ofInt0 : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
private theorem bv64_65536_eq_ofInt : (65536 : BitVec 64) = BitVec.ofInt 64 65536 := by decide
private theorem xform_0_inI64 : xformInI64Range 0 := by unfold xformInI64Range; omega
private theorem xform_65536_inI64 : xformInI64Range 65536 := by unfold xformInI64Range; omega

private theorem mirror_plane_valid_and_inI64 {nxBv nyBv nzBv dBv : BitVec 64}
    (hNxOk : ¬ BitVec.toNat (512 : BitVec 64) <
      (nxBv.toNat + BitVec.toNat (256 : BitVec 64)) % 2 ^ 64)
    (hNyOk : ¬ BitVec.toNat (512 : BitVec 64) <
      (nyBv.toNat + BitVec.toNat (256 : BitVec 64)) % 2 ^ 64)
    (hNzOk : ¬ BitVec.toNat (512 : BitVec 64) <
      (nzBv.toNat + BitVec.toNat (256 : BitVec 64)) % 2 ^ 64)
    (hDOk : ¬ BitVec.toNat (524288 : BitVec 64) <
      (dBv.toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (hN2Pos : (nxBv * nxBv + nyBv * nyBv + nzBv * nzBv).sle 0 = false)
    (hN2LeM : (65536 : BitVec 64).slt (nxBv * nxBv + nyBv * nyBv + nzBv * nzBv) = false)
    (hTxOk : ¬ BitVec.toNat (524288 : BitVec 64) <
      (dBv.toNat * nxBv.toNat + dBv.toNat * nxBv.toNat +
        BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (hTyOk : ¬ BitVec.toNat (524288 : BitVec 64) <
      (dBv.toNat * nyBv.toNat + dBv.toNat * nyBv.toNat +
        BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (hTzOk : ¬ BitVec.toNat (524288 : BitVec 64) <
      (dBv.toNat * nzBv.toNat + dBv.toNat * nzBv.toNat +
        BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    XformMirrorPlaneValid nxBv.toInt nyBv.toInt nzBv.toInt dBv.toInt ∧
    XformMat3InI64 (xformMakeMirrorPlane nxBv.toInt nyBv.toInt nzBv.toInt dBv.toInt) := by
  have hnxB := bv64_bv_cayley_ok_xp hNxOk; have hnyB := bv64_bv_cayley_ok_xp hNyOk
  have hnzB := bv64_bv_cayley_ok_xp hNzOk; have hdB := bv64_bv_coord_ok_xp hDOk
  have hn2R := mirror_n2_inI64 hnxB hnyB hnzB
  have hN2Bv : nxBv * nxBv + nyBv * nyBv + nzBv * nzBv =
      BitVec.ofInt 64 (nxBv.toInt * nxBv.toInt + nyBv.toInt * nyBv.toInt +
        nzBv.toInt * nzBv.toInt) := by
    simp only [← bv64_ofInt_add_xp, ← bv64_ofInt_mul_xp, BitVec.ofInt_toInt]
  rw [hN2Bv, bv64_zero_eq_ofInt0] at hN2Pos
  rw [hN2Bv, bv64_65536_eq_ofInt] at hN2LeM
  rw [← bv64_mul2_add_toNat] at hTxOk hTyOk hTzOk
  have hValid : XformMirrorPlaneValid nxBv.toInt nyBv.toInt nzBv.toInt dBv.toInt :=
    ⟨hnxB.1, hnxB.2, hnyB.1, hnyB.2, hnzB.1, hnzB.2,
     (bv64_ofInt_sle_false_iff_xp hn2R xform_0_inI64).mp hN2Pos,
     (bv64_ofInt_slt_false_iff_xp xform_65536_inI64 hn2R).mp hN2LeM, hdB,
     bv64_coord_ok_xp (mirror_t_inI64 hdB hnxB) hTxOk,
     bv64_coord_ok_xp (mirror_t_inI64 hdB hnyB) hTyOk,
     bv64_coord_ok_xp (mirror_t_inI64 hdB hnzB) hTzOk⟩
  refine ⟨hValid, xformMat3InI64_of_bounded (xform_mirror_plane_ortho hValid).1.1
    (by dsimp [xformMakeMirrorPlane]; unfold xformInI64Range; omega)
    (by dsimp [xformMakeMirrorPlane]; unfold xformInI64Range; omega)
    (by dsimp [xformMakeMirrorPlane]; unfold xformInI64Range; omega)⟩

private theorem mirror_diag_eq {a b : BitVec 64} {av bv : Int}
    (ha : a = BitVec.ofInt 64 av) (hb : b = BitVec.ofInt 64 bv) :
    a - (2 : BitVec 64) * b * b = BitVec.ofInt 64 (av - 2 * bv * bv) := by
  rw [ha, hb]; simp only [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
    bv64_ofInt_mul_xp, bv64_ofInt_sub_xp]

private theorem mirror_off_eq (a b : BitVec 64) :
    (0 : BitVec 64) - (2 : BitVec 64) * a * b =
      BitVec.ofInt 64 (-(2 * a.toInt * b.toInt)) := by
  simp only [show (0 : BitVec 64) = 0#64 from rfl, ← bv64_zero_sub_ofInt_xp,
    ← bv64_ofInt_mul_xp, BitVec.ofInt_toInt]; rfl

private theorem mirror_t_sum_eq (d n : BitVec 64) :
    d * n + d * n = BitVec.ofInt 64 (2 * d.toInt * n.toInt) := by
  have h2 : 2 * d.toInt * n.toInt = d.toInt * n.toInt + d.toInt * n.toInt := by
    rw [Int.mul_assoc]; omega
  rw [h2]; simp only [← bv64_ofInt_add_xp, ← bv64_ofInt_mul_xp, BitVec.ofInt_toInt]

public theorem brep_xform_make_mirror_plane_wp (Γ : Env) :
    ∀ xs m Q X, brepXformMakeMirrorPlaneSpec xs m Q X →
      Func.wp Γ brep_xform_make_mirror_plane.body xs m Q X := by
  dsimp [brep_xform_make_mirror_plane]
  rintro ⟨nxBv, nyBv, nzBv, dBv, outPtr, ⟨⟩⟩ m Q X ⟨R, hm, hQ0⟩
  dsimp only at hQ0
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hN2Bv : nxBv * nxBv + nyBv * nyBv + nzBv * nzBv =
      BitVec.ofInt 64 (nxBv.toInt * nxBv.toInt + nyBv.toInt * nyBv.toInt +
        nzBv.toInt * nzBv.toInt) := by
    simp only [← bv64_ofInt_add_xp, ← bv64_ofInt_mul_xp, BitVec.ofInt_toInt]
  unfold Func.wp brep_xform_make_mirror_plane_body
  sym =>
    fsteps_nogrp
    · ftactic => exact fail6_mat_post (fun hv => bv64_bv_cayley_fail_xp hc ⟨hv.1, hv.2.1⟩) hQ
    · ftactic =>
        exact fail6_mat_post (fun hv => bv64_bv_cayley_fail_xp hc ⟨hv.2.2.1, hv.2.2.2.1⟩) hQ
    · ftactic =>
        exact fail6_mat_post (fun hv => bv64_bv_cayley_fail_xp hc ⟨hv.2.2.2.2.1, hv.2.2.2.2.2.1⟩) hQ
    · ftactic =>
        exact fail6_mat_post (fun hv => bv64_bv_coord_fail_xp hc hv.2.2.2.2.2.2.2.2.1) hQ
    · ftactic =>
        rw [hN2Bv, bv64_zero_eq_ofInt0] at hc
        exact fail6_mat_post (fun hv => by
          have hn2R := mirror_n2_inI64 ⟨hv.1, hv.2.1⟩ ⟨hv.2.2.1, hv.2.2.2.1⟩
            ⟨hv.2.2.2.2.1, hv.2.2.2.2.2.1⟩
          have hle := (bv64_ofInt_sle_true_iff_xp hn2R xform_0_inI64).mp hc
          have := hv.2.2.2.2.2.2.1; omega) hQ
    · ftactic =>
        rw [hN2Bv, bv64_65536_eq_ofInt] at hc
        exact fail6_mat_post (fun hv => by
          have hn2R := mirror_n2_inI64 ⟨hv.1, hv.2.1⟩ ⟨hv.2.2.1, hv.2.2.2.1⟩
            ⟨hv.2.2.2.2.1, hv.2.2.2.2.2.1⟩
          have hgt := (bv64_ofInt_slt_true_iff_xp xform_65536_inI64 hn2R).mp hc
          have := hv.2.2.2.2.2.2.2.1; unfold xformMirrorNormSqBound at this; omega) hQ
    · ftactic =>
        rw [← bv64_mul2_add_toNat] at hc
        exact fail6_mat_post (fun hv => bv64_coord_fail_xp
          (mirror_t_inI64 hv.2.2.2.2.2.2.2.2.1 ⟨hv.1, hv.2.1⟩) hc hv.2.2.2.2.2.2.2.2.2.1) hQ
    · ftactic =>
        rw [← bv64_mul2_add_toNat] at hc
        exact fail6_mat_post (fun hv => bv64_coord_fail_xp
          (mirror_t_inI64 hv.2.2.2.2.2.2.2.2.1 ⟨hv.2.2.1, hv.2.2.2.1⟩) hc
          hv.2.2.2.2.2.2.2.2.2.2.1) hQ
    · ftactic =>
        rw [← bv64_mul2_add_toNat] at hc
        exact fail6_mat_post (fun hv => bv64_coord_fail_xp
          (mirror_t_inI64 hv.2.2.2.2.2.2.2.2.1 ⟨hv.2.2.2.2.1, hv.2.2.2.2.2.1⟩) hc
          hv.2.2.2.2.2.2.2.2.2.2.2) hQ
    ftactic =>
      rename_i hNxOk hNyOk hNzOk hDOk hN2Pos hN2LeM hTxOk hTyOk
      obtain ⟨hValid, hIn⟩ :=
        mirror_plane_valid_and_inI64 hNxOk hNyOk hNzOk hDOk hN2Pos hN2LeM hTxOk hTyOk hc
      obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13,
        ok14, ok15, hm'⟩ := xformMat3Slot_store
          (xformMakeMirrorPlane nxBv.toInt nyBv.toInt nzBv.toInt dBv.toInt) hIn hm
      sym =>
        fsteps_nogrp; ftactic =>
          apply wp_store64_m0_eq (mirror_diag_eq hN2Bv (bv64_ofInt_toInt_eq_xp nxBv).symm) ok0
        fsteps_nogrp; ftactic => apply wp_store64_mk_eq (mirror_off_eq nxBv nyBv) (by decide) ok1
        fsteps_nogrp; ftactic => apply wp_store64_mk_eq (mirror_off_eq nxBv nzBv) (by decide) ok2
        fsteps_nogrp; ftactic => apply wp_store64_mk_eq (mirror_off_eq nyBv nxBv) (by decide) ok3
        fsteps_nogrp; ftactic =>
          apply wp_store64_mk_eq (mirror_diag_eq hN2Bv (bv64_ofInt_toInt_eq_xp nyBv).symm)
            (by decide) ok4
        fsteps_nogrp; ftactic => apply wp_store64_mk_eq (mirror_off_eq nyBv nzBv) (by decide) ok5
        fsteps_nogrp; ftactic => apply wp_store64_mk_eq (mirror_off_eq nzBv nxBv) (by decide) ok6
        fsteps_nogrp; ftactic => apply wp_store64_mk_eq (mirror_off_eq nzBv nyBv) (by decide) ok7
        fsteps_nogrp; ftactic =>
          apply wp_store64_mk_eq (mirror_diag_eq hN2Bv (bv64_ofInt_toInt_eq_xp nzBv).symm)
            (by decide) ok8
        fsteps_nogrp; ftactic => apply wp_store64_xp_eq hN2Bv ok9
        fsteps_nogrp; ftactic => apply wp_store64_xp_eq (mirror_t_sum_eq dBv nxBv) ok10
        fsteps_nogrp; ftactic => apply wp_store64_xp_eq (mirror_t_sum_eq dBv nyBv) ok11
        fsteps_nogrp; ftactic => apply wp_store64_xp_eq (mirror_t_sum_eq dBv nzBv) ok12
        fsteps_nogrp; ftactic =>
          apply wp_store64_xp_eq (show (0#64 : BitVec 64) - 1 = BitVec.ofInt 64 (-1) from by decide)
            ok13
        fsteps_nogrp; ftactic => apply wp_store64_xp ok14
        fsteps_nogrp; ftactic => apply wp_store64_xp ok15
        fsteps_nogrp
        ftactic =>
          exact hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => hValid, fun _ => rfl⟩
            (fun _ => hm') (fun h => absurd h (by decide))

public theorem brep_xform_compose_mat_wp (Γ : Env)
    (hDet : Γ.Has "brep_xform_mat_det_sign" brepXformMatDetSignSpec) :
    ∀ xs m Q X, brepXformComposeMatSpec xs m Q X →
      Func.wp Γ brep_xform_compose_mat.body xs m Q X := by
  dsimp [brep_xform_compose_mat]
  rintro ⟨aPtr, bPtr, outPtr, ⟨⟩⟩ m Q X ⟨a, b, R, hm, hRoR, hQ0⟩
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoA : XformMat3RoAt aPtr a m := xformMat3RoAt_frame hm (fun mR h => (hRoR mR h).1)
  have hRoB : XformMat3RoAt bPtr b m := xformMat3RoAt_frame hm (fun mR h => (hRoR mR h).2)
  unfold Func.wp brep_xform_compose_mat_body
  apply wp_call_of_spec; apply hDet
  dsimp only [vals, Arg.val, brepXformMatDetSignSpec]
  refine ⟨a, hRoA, fun ka hKa hRa hMa hNa => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : ka = 0#64 := by assumption
        exact fail6_mat_post (fun hv => hNa.mp h0 hv.1) hQ
    ftactic =>
    have hKaNz : ka ≠ 0#64 := by assumption
    have hOkA : XformOrthoOk a := by
      rcases hKa with rfl | rfl | rfl
      · exact False.elim (hKaNz rfl)
      · exact Or.inl (hRa.mp rfl)
      · exact Or.inr (hMa.mp rfl)
    apply wp_call_of_spec; apply hDet
    dsimp only [vals, Arg.val, brepXformMatDetSignSpec]
    refine ⟨b, hRoB, fun kb hKb hRb hMb hNb => ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
          have h0 : kb = 0#64 := by assumption
          exact fail6_mat_post (fun hv => hNb.mp h0 hv.2.1) hQ
      ftactic =>
      have hKbNz : kb ≠ 0#64 := by assumption
      have hOkB : XformOrthoOk b := by
        rcases hKb with rfl | rfl | rfl
        · exact False.elim (hKbNz rfl)
        · exact Or.inl (hRb.mp rfl)
        · exact Or.inr (hMb.mp rfl)
      rcases hRoA with ⟨_, la00, la01, la02, la10, la11, la12, la20, la21, la22, las,
        latx, laty, latz, _, _, _⟩
      rcases hRoB with ⟨_, lb00, lb01, lb02, lb10, lb11, lb12, lb20, lb21, lb22, lbs,
        lbtx, lbty, lbtz, _, _, _⟩
      rcases hOkA.elim (·.1) (·.1) with ⟨has1, has2, ha00, ha01, ha02, ha10, ha11, ha12,
        ha20, ha21, ha22, hatx, haty, hatz⟩
      rcases hOkB.elim (·.1) (·.1) with ⟨hbs1, hbs2, hb00, hb01, hb02, hb10, hb11, hb12,
        hb20, hb21, hb22, hbtx, hbty, hbtz⟩
      have hasB : xformInCoordBound a.s := ⟨by unfold xformCoordBound; omega, has2⟩
      have hbsB : xformInCoordBound b.s := ⟨by unfold xformCoordBound; omega, hbs2⟩
      have hcsR : xformInI64Range (a.s * b.s) := by
        have := xform_coord_prod_bound hasB hbsB; unfold xformInI64Range; omega
      have h1R : xformInI64Range 1 := by unfold xformInI64Range; omega
      have hMaxR : xformInI64Range 262144 := by unfold xformInI64Range; omega
      have hDotR : ∀ {x0 x1 x2 y0 y1 y2 : Int},
          xformInCoordBound x0 → xformInCoordBound x1 → xformInCoordBound x2 →
          xformInCoordBound y0 → xformInCoordBound y1 → xformInCoordBound y2 →
          xformInI64Range (x0 * y0 + x1 * y1 + x2 * y2) := fun x0 x1 x2 y0 y1 y2 => by
        have := xform_dot3_bound x0 x1 x2 y0 y1 y2; unfold xformInI64Range; omega
      have hTrR : ∀ {x0 x1 x2 y0 y1 y2 z0 z1 : Int},
          xformInCoordBound x0 → xformInCoordBound x1 → xformInCoordBound x2 →
          xformInCoordBound y0 → xformInCoordBound y1 → xformInCoordBound y2 →
          xformInCoordBound z0 → xformInCoordBound z1 →
          xformInI64Range (x0 * y0 + x1 * y1 + x2 * y2 + z0 * z1) :=
        fun x0 x1 x2 y0 y1 y2 z0 z1 => by
          have h1 := xform_dot3_bound x0 x1 x2 y0 y1 y2
          have h2 := xform_coord_prod_bound z0 z1; unfold xformInI64Range; omega
      have hc00R := hDotR ha00 ha01 ha02 hb00 hb10 hb20
      have hc01R := hDotR ha00 ha01 ha02 hb01 hb11 hb21
      have hc02R := hDotR ha00 ha01 ha02 hb02 hb12 hb22
      have hc10R := hDotR ha10 ha11 ha12 hb00 hb10 hb20
      have hc11R := hDotR ha10 ha11 ha12 hb01 hb11 hb21
      have hc12R := hDotR ha10 ha11 ha12 hb02 hb12 hb22
      have hc20R := hDotR ha20 ha21 ha22 hb00 hb10 hb20
      have hc21R := hDotR ha20 ha21 ha22 hb01 hb11 hb21
      have hc22R := hDotR ha20 ha21 ha22 hb02 hb12 hb22
      have hctxR := hTrR ha00 ha01 ha02 hbtx hbty hbtz hbsB hatx
      have hctyR := hTrR ha10 ha11 ha12 hbtx hbty hbtz hbsB haty
      have hctzR := hTrR ha20 ha21 ha22 hbtx hbty hbtz hbsB hatz
      sym =>
        fsteps_nogrp; ftactic => apply wp_load64_xp las
        fsteps_nogrp; ftactic => apply wp_load64_xp lbs
        fsteps_nogrp
        · ftactic =>
            rw [bv64_ofInt_mul_xp] at hc
            have h := (bv64_ofInt_slt_true_iff_xp hcsR h1R).mp hc
            exact fail6_mat_post
              (fun hv => by have := hv.2.2.1; dsimp [xformComposeMat] at this; omega) hQ
        · ftactic =>
            rw [bv64_ofInt_mul_xp] at hc
            have h := (bv64_ofInt_slt_true_iff_xp hMaxR hcsR).mp hc
            exact fail6_mat_post (fun hv => by
              have := hv.2.2.2.1; dsimp [xformComposeMat] at this
              unfold xformCoordBound at this; omega) hQ
        ftactic =>
        rename_i hCsGe
        rw [bv64_ofInt_mul_xp] at hCsGe hc
        have hcsGe1 := (bv64_ofInt_slt_false_iff_xp hcsR h1R).mp hCsGe
        have hcsLeMax := (bv64_ofInt_slt_false_iff_xp hMaxR hcsR).mp hc
        sym =>
          fsteps_nogrp; ftactic => apply wp_load64_m0 la00
          fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) la01
          fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) la02
          fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) la10
          fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) la11
          fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) la12
          fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) la20
          fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) la21
          fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) la22
          fsteps_nogrp; ftactic => apply wp_load64_m0 lb00
          fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) lb01
          fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) lb02
          fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) lb10
          fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) lb11
          fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) lb12
          fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) lb20
          fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) lb21
          fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) lb22
          fsteps_nogrp; ftactic => apply wp_load64_xp lbtx
          fsteps_nogrp; ftactic => apply wp_load64_xp lbty
          fsteps_nogrp; ftactic => apply wp_load64_xp lbtz
          fsteps_nogrp; ftactic => apply wp_load64_xp latx
          fsteps_nogrp; ftactic => apply wp_load64_xp laty
          fsteps_nogrp; ftactic => apply wp_load64_xp latz
          fsteps_nogrp
          · ftactic =>
              rw [← bv64_dot3_add_toNat] at hc
              exact fail6_mat_post (fun hv => bv64_coord_fail_xp hc00R hc hv.2.2.2.2.1) hQ
          · ftactic =>
              rw [← bv64_dot3_add_toNat] at hc
              exact fail6_mat_post (fun hv => bv64_coord_fail_xp hc01R hc hv.2.2.2.2.2.1) hQ
          · ftactic =>
              rw [← bv64_dot3_add_toNat] at hc
              exact fail6_mat_post (fun hv => bv64_coord_fail_xp hc02R hc hv.2.2.2.2.2.2.1) hQ
          · ftactic =>
              rw [← bv64_dot3_add_toNat] at hc
              exact fail6_mat_post (fun hv => bv64_coord_fail_xp hc10R hc hv.2.2.2.2.2.2.2.1) hQ
          · ftactic =>
              rw [← bv64_dot3_add_toNat] at hc
              exact fail6_mat_post (fun hv => bv64_coord_fail_xp hc11R hc hv.2.2.2.2.2.2.2.2.1) hQ
          · ftactic =>
              rw [← bv64_dot3_add_toNat] at hc
              exact fail6_mat_post
                (fun hv => bv64_coord_fail_xp hc12R hc hv.2.2.2.2.2.2.2.2.2.1) hQ
          · ftactic =>
              rw [← bv64_dot3_add_toNat] at hc
              exact fail6_mat_post
                (fun hv => bv64_coord_fail_xp hc20R hc hv.2.2.2.2.2.2.2.2.2.2.1) hQ
          · ftactic =>
              rw [← bv64_dot3_add_toNat] at hc
              exact fail6_mat_post
                (fun hv => bv64_coord_fail_xp hc21R hc hv.2.2.2.2.2.2.2.2.2.2.2.1) hQ
          · ftactic =>
              rw [← bv64_dot3_add_toNat] at hc
              exact fail6_mat_post
                (fun hv => bv64_coord_fail_xp hc22R hc hv.2.2.2.2.2.2.2.2.2.2.2.2.1) hQ
          · ftactic =>
              rw [← bv64_tr4_add_toNat] at hc
              exact fail6_mat_post
                (fun hv => bv64_coord_fail_xp hctxR hc hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hQ
          · ftactic =>
              rw [← bv64_tr4_add_toNat] at hc
              exact fail6_mat_post
                (fun hv => bv64_coord_fail_xp hctyR hc hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hQ
          · ftactic =>
              rw [← bv64_tr4_add_toNat] at hc
              exact fail6_mat_post
                (fun hv => bv64_coord_fail_xp hctzR hc hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) hQ
          ftactic =>
          rename_i o0 o1 o2 o3 o4 o5 o6 o7 o8 ot0 ot1
          rw [← bv64_dot3_add_toNat] at o0 o1 o2 o3 o4 o5 o6 o7 o8
          rw [← bv64_tr4_add_toNat] at ot0 ot1 hc
          have hValid : XformComposeValid a b :=
            ⟨hOkA, hOkB, ⟨hcsGe1, hcsLeMax,
              bv64_coord_ok_xp hc00R o0, bv64_coord_ok_xp hc01R o1, bv64_coord_ok_xp hc02R o2,
              bv64_coord_ok_xp hc10R o3, bv64_coord_ok_xp hc11R o4, bv64_coord_ok_xp hc12R o5,
              bv64_coord_ok_xp hc20R o6, bv64_coord_ok_xp hc21R o7, bv64_coord_ok_xp hc22R o8,
              bv64_coord_ok_xp hctxR ot0, bv64_coord_ok_xp hctyR ot1,
              bv64_coord_ok_xp hctzR hc⟩⟩
          let ds : Int := if ka = kb then 1 else -1
          have hIn : XformMat3InI64 (xformComposeMat a b ds) :=
            ⟨hc00R, hc01R, hc02R, hc10R, hc11R, hc12R, hc20R, hc21R, hc22R, hcsR,
             hctxR, hctyR, hctzR,
             by dsimp [xformComposeMat, ds]; split <;> (unfold xformInI64Range; omega),
             by dsimp [xformComposeMat]; unfold xformInI64Range; omega,
             by dsimp [xformComposeMat]; unfold xformInI64Range; omega⟩
          obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12,
            ok13, ok14, ok15, hm'⟩ := xformMat3Slot_store (xformComposeMat a b ds) hIn hm
          have hDsSame : (XformOrthoRigid a ∧ XformOrthoRigid b ∨
              XformOrthoMirror a ∧ XformOrthoMirror b) → ds = 1 := by
            rintro (⟨ra, rb⟩ | ⟨ma, mb⟩)
            · have := hRa.mpr ra; have := hRb.mpr rb; simp [ds, *]
            · have := hMa.mpr ma; have := hMb.mpr mb; simp [ds, *]
          have hDsDiff : (XformOrthoRigid a ∧ XformOrthoMirror b ∨
              XformOrthoMirror a ∧ XformOrthoRigid b) → ds = -1 := by
            rintro (⟨ra, mb⟩ | ⟨ma, rb⟩)
            · have := hRa.mpr ra; have := hMb.mpr mb; simp [ds, *]
            · have := hMa.mpr ma; have := hRb.mpr rb; simp [ds, *]
          apply wp_join_group (ts := [i64])
            (P := fun (cdetV, ()) m1 => m1 = m ∧ cdetV = BitVec.ofInt 64 ds)
          · rintro _Jc ⟨cdetV, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
            simp only [bv64_ofInt_mul_xp, bv64_ofInt_add_xp]
            sym =>
              fsteps_nogrp; ftactic => apply wp_store64_m0 ok0
              fsteps_nogrp; ftactic => apply wp_store64_mk (by decide) ok1
              fsteps_nogrp; ftactic => apply wp_store64_mk (by decide) ok2
              fsteps_nogrp; ftactic => apply wp_store64_mk (by decide) ok3
              fsteps_nogrp; ftactic => apply wp_store64_mk (by decide) ok4
              fsteps_nogrp; ftactic => apply wp_store64_mk (by decide) ok5
              fsteps_nogrp; ftactic => apply wp_store64_mk (by decide) ok6
              fsteps_nogrp; ftactic => apply wp_store64_mk (by decide) ok7
              fsteps_nogrp; ftactic => apply wp_store64_mk (by decide) ok8
              fsteps_nogrp; ftactic => apply wp_store64_xp ok9
              fsteps_nogrp; ftactic => apply wp_store64_xp ok10
              fsteps_nogrp; ftactic => apply wp_store64_xp ok11
              fsteps_nogrp; ftactic => apply wp_store64_xp ok12
              fsteps_nogrp; ftactic => apply wp_store64_xp ok13
              fsteps_nogrp; ftactic => apply wp_store64_xp ok14
              fsteps_nogrp; ftactic => apply wp_store64_xp ok15
              fsteps_nogrp
              ftactic =>
                exact hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => hValid, fun _ => rfl⟩
                  (fun _ => ⟨ds, hDsSame, hDsDiff, hm'⟩) (fun h => absurd h (by decide))
          · intro _Jc _hJc
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hNe : ka ≠ kb := by assumption
                  exact ⟨rfl, by simp [ds, hNe]⟩
              · ftactic =>
                  have hEq : ka = kb := by assumption
                  exact ⟨rfl, by simp [ds, hEq]⟩

/-! ## 4. Vertex & Plane Validators & Transformers (`Helper 2`, `Helper 3`, `6`, `7`) -/

private theorem xform_plane_nz_of_or3 {a b c : Int}
    (haR : xformInI64Range a) (hbR : xformInI64Range b) (hcR : xformInI64Range c)
    (hNzBv : ((BitVec.ofInt 64 a ||| BitVec.ofInt 64 b) ||| BitVec.ofInt 64 c) ≠ 0#64) :
    a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
  apply Classical.byContradiction; intro hAll
  exact hNzBv ((bv64_or3_eq_zero_iff_xp _ _ _).mpr
    ⟨(bv64_ofInt_eq_zero_iff_xp haR).mpr (Classical.byContradiction fun h => hAll (Or.inl h)),
     (bv64_ofInt_eq_zero_iff_xp hbR).mpr
       (Classical.byContradiction fun h => hAll (Or.inr (Or.inl h))),
     (bv64_ofInt_eq_zero_iff_xp hcR).mpr
       (Classical.byContradiction fun h => hAll (Or.inr (Or.inr h)))⟩)

public theorem brep_xform_check_verts_wf_wp (Γ : Env) :
    ∀ xs m Q X, brepXformCheckVertsWfSpec xs m Q X →
      Func.wp Γ brep_xform_check_verts_wf.body xs m Q X := by
  dsimp [brep_xform_check_verts_wf]
  rintro ⟨vPtr, nVBv, ⟨⟩⟩ m Q X ⟨vs, rfl, hArr, hQ0⟩
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hLenLt := hArr.1
  have hLen64 := bv64_ofNat_toNat_xp (n := vs.length) (by omega)
  have hMaxN : (0x0FFFFFFF : BitVec 64).toNat = xformMaxCount := rfl
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1R : xformInI64Range 1 := by unfold xformInI64Range; omega
  unfold Func.wp brep_xform_check_verts_wf_body
  sym =>
    fsteps_nogrp
    · ftactic => exact fail6_wf_post (fun hw => by have := hw.1; omega) hQ
    ftactic =>
    have hLeMax : vs.length ≤ xformMaxCount := by omega
    floop_inv
      (inv := fun (i, ()) ml =>
        ml = m ∧ i.toNat ≤ vs.length ∧
        ∀ (k : Nat) (hk : k < vs.length), k < i.toNat → XformVertWf (vs[k]'hk))
      (μ := fun (i, ()) => vs.length - i.toNat)
    · fjump; exact ⟨rfl, by omega, fun _ _ hk => by omega⟩
    · rename_i ih hiLe hPrev
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hiLt : i.toNat < vs.length := by omega
            have hi1Nat := bv64_add1_toNat_xp (x := i) (by omega)
            have hV := hArr.2 i.toNat hiLt
            rw [← bv64_mul32_xp] at hV
            rcases hV with ⟨hxR, hyR, hzR, hwR, lx, ly, lz, lw⟩
            sym =>
              fsteps_nogrp; ftactic => apply wp_load64_xp lx
              fsteps_nogrp; ftactic => apply wp_load64_xp ly
              fsteps_nogrp; ftactic => apply wp_load64_xp lz
              fsteps_nogrp; ftactic => apply wp_load64_xp lw
              fsteps_nogrp
              · ftactic =>
                  exact fail6_wf_post
                    (fun hw => bv64_coord_fail_xp hxR hc (hw.2 i.toNat hiLt).1) hQ
              · ftactic =>
                  exact fail6_wf_post
                    (fun hw => bv64_coord_fail_xp hyR hc (hw.2 i.toNat hiLt).2.1) hQ
              · ftactic =>
                  exact fail6_wf_post
                    (fun hw => bv64_coord_fail_xp hzR hc (hw.2 i.toNat hiLt).2.2.1) hQ
              · ftactic =>
                  exact fail6_wf_post (fun hw =>
                    hc ((bv64_ofInt_eq_iff_xp hwR h1R).mpr (hw.2 i.toNat hiLt).2.2.2)) hQ
              · ftactic => omega
              · ftactic =>
                  rename_i hxOk hyOk hzOk
                  have hWfI : XformVertWf (vs[i.toNat]'hiLt) :=
                    ⟨bv64_coord_ok_xp hxR hxOk, bv64_coord_ok_xp hyR hyOk,
                     bv64_coord_ok_xp hzR hzOk, (bv64_ofInt_eq_iff_xp hwR h1R).mp hc⟩
                  refine ⟨rfl, by omega, fun k hk hkl => ?_⟩
                  by_cases hke : k = i.toNat
                  · subst hke; exact hWfI
                  · exact hPrev k hk (by omega)
        · ftactic =>
            have hiEq : i.toNat = vs.length := by omega
            exact hQ.val 1#64 (Or.inl rfl)
              ⟨fun _ => ⟨hLeMax, fun k hk => hPrev k hk (by omega)⟩, fun _ => rfl⟩

public theorem brep_xform_check_planes_wf_wp (Γ : Env) :
    ∀ xs m Q X, brepXformCheckPlanesWfSpec xs m Q X →
      Func.wp Γ brep_xform_check_planes_wf.body xs m Q X := by
  dsimp [brep_xform_check_planes_wf]
  rintro ⟨pPtr, nFBv, scBv, ⟨⟩⟩ m Q X ⟨pls, rfl, hArr, hQ0⟩
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hLenLt := hArr.1
  have hLen64 := bv64_ofNat_toNat_xp (n := pls.length) (by omega)
  have hMaxN : (0x0FFFFFFF : BitVec 64).toNat = xformMaxCount := rfl
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1R : xformInI64Range 1 := by unfold xformInI64Range; omega
  let scBool : Bool := decide (scBv ≠ 0#64)
  unfold Func.wp brep_xform_check_planes_wf_body
  sym =>
    fsteps_nogrp
    · ftactic => exact fail6_wf_post (fun hw => by have := hw.1; omega) hQ
    ftactic =>
    have hLeMax : pls.length ≤ xformMaxCount := by omega
    floop_inv
      (inv := fun (i, ()) ml =>
        ml = m ∧ i.toNat ≤ pls.length ∧
        ∀ (k : Nat) (hk : k < pls.length), k < i.toNat → XformPlaneWf scBool (pls[k]'hk))
      (μ := fun (i, ()) => pls.length - i.toNat)
    · fjump; exact ⟨rfl, by omega, fun _ _ hk => by omega⟩
    · rename_i ih hiLe hPrev
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hiLt : i.toNat < pls.length := by omega
            have hi1Nat := bv64_add1_toNat_xp (x := i) (by omega)
            have hP := hArr.2 i.toNat hiLt
            rw [← bv64_mul64_xp] at hP
            rcases hP with ⟨haR, hbR, hcR, hdR, hscR, _, _, _, la, lb, lc, ld, lsc, _, _, _⟩
            sym =>
              fsteps_nogrp; ftactic => apply wp_load64_xp la
              fsteps_nogrp; ftactic => apply wp_load64_xp lb
              fsteps_nogrp; ftactic => apply wp_load64_xp lc
              fsteps_nogrp; ftactic => apply wp_load64_xp ld
              fsteps_nogrp; ftactic => apply wp_load64_xp lsc
              fsteps_nogrp
              · ftactic =>
                  exact fail6_wf_post
                    (fun hw => bv64_coord_fail_xp haR hc (hw.2 i.toNat hiLt).1) hQ
              · ftactic =>
                  exact fail6_wf_post
                    (fun hw => bv64_coord_fail_xp hbR hc (hw.2 i.toNat hiLt).2.1) hQ
              · ftactic =>
                  exact fail6_wf_post
                    (fun hw => bv64_coord_fail_xp hcR hc (hw.2 i.toNat hiLt).2.2.1) hQ
              · ftactic =>
                  have ⟨h0a, h0b, h0c⟩ := (bv64_or3_eq_zero_iff_xp _ _ _).mp hc
                  have haZ := (bv64_ofInt_eq_zero_iff_xp haR).mp h0a
                  have hbZ := (bv64_ofInt_eq_zero_iff_xp hbR).mp h0b
                  have hcZ := (bv64_ofInt_eq_zero_iff_xp hcR).mp h0c
                  exact fail6_wf_post (fun hw => by
                    rcases (hw.2 i.toNat hiLt).2.2.2.1 with h | h | h
                    · exact h haZ
                    · exact h hbZ
                    · exact h hcZ) hQ
              · ftactic =>
                  exact fail6_wf_post (fun hw =>
                    hc ((bv64_ofInt_eq_iff_xp hscR h1R).mpr (hw.2 i.toNat hiLt).2.2.2.2.2)) hQ
              ftactic =>
              rename_i haOk hbOk hcOk hNzBv
              have hSc1 := (bv64_ofInt_eq_iff_xp hscR h1R).mp hc
              have hNz := xform_plane_nz_of_or3 haR hbR hcR hNzBv
              have haB := bv64_coord_ok_xp haR haOk
              have hbB := bv64_coord_ok_xp hbR hbOk
              have hcB := bv64_coord_ok_xp hcR hcOk
              apply wp_join_group (ts := [])
                (P := fun () m1 => m1 = m ∧ XformPlaneWf scBool (pls[i.toNat]'hiLt))
              · rintro _Jp ⟨⟩ m1 ⟨rfl, hWfI⟩
                sym =>
                  fsteps_nogrp
                  · ftactic => omega
                  · ftactic =>
                      refine ⟨rfl, by omega, fun k hk hkl => ?_⟩
                      by_cases hke : k = i.toNat
                      · subst hke; exact hWfI
                      · exact hPrev k hk (by omega)
              · intro _Jp _hJp
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i hSc0
                      exact fail6_wf_post (fun hw => by
                        have hd := (hw.2 i.toNat hiLt).2.2.2.2.1
                        split at hd
                        · rename_i hD; exact False.elim (of_decide_eq_true hD hSc0)
                        · exact bv64_planeD38_fail_xp hdR hc hd) hQ
                  · ftactic =>
                      rename_i hSc0
                      refine ⟨rfl, haB, hbB, hcB, hNz, ?_, hSc1⟩
                      split
                      · rename_i hD; exact False.elim (of_decide_eq_true hD hSc0)
                      · exact bv64_planeD38_ok_xp hdR hc
                  · ftactic =>
                      rename_i hScNe0
                      exact fail6_wf_post (fun hw => by
                        have hd := (hw.2 i.toNat hiLt).2.2.2.2.1
                        split at hd
                        · exact bv64_planeD26_fail_xp hdR hc hd
                        · rename_i hD
                          exact False.elim (of_decide_eq_false (Bool.eq_false_iff.mpr hD) hScNe0))
                        hQ
                  · ftactic =>
                      rename_i hScNe0
                      refine ⟨rfl, haB, hbB, hcB, hNz, ?_, hSc1⟩
                      split
                      · exact bv64_planeD26_ok_xp hdR hc
                      · rename_i hD
                        exact False.elim (of_decide_eq_false (Bool.eq_false_iff.mpr hD) hScNe0)
        · ftactic =>
            have hiEq : i.toNat = pls.length := by omega
            exact hQ.val 1#64 (Or.inl rfl)
              ⟨fun _ => ⟨hLeMax, fun k hk => hPrev k hk (by omega)⟩, fun _ => rfl⟩

public theorem brep_xform_apply_points_wp (Γ : Env)
    (hDet : Γ.Has "brep_xform_mat_det_sign" brepXformMatDetSignSpec)
    (hVWf : Γ.Has "brep_xform_check_verts_wf" brepXformCheckVertsWfSpec) :
    ∀ xs m Q X, brepXformApplyPointsSpec xs m Q X →
      Func.wp Γ brep_xform_apply_points.body xs m Q X := by
  dsimp [brep_xform_apply_points]
  rintro ⟨matPtr, srcPtr, nVBv, dstPtr, capBv, ⟨⟩⟩ m Q X
    ⟨mat, vs, R, rfl, hCapLt, hm, hRoR, hQ0⟩
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoM : XformMat3RoAt matPtr mat m := xformMat3RoAt_frame hm (fun mR h => (hRoR mR h).1)
  have hRoV : XformVertRoArrayAt srcPtr vs m :=
    xformVertRoArrayAt_frame hm (fun mR h => (hRoR mR h).2)
  have hLenLt := hRoV.1
  have hLen64 := bv64_ofNat_toNat_xp (n := vs.length) (by omega)
  have hMaxN : (0x0FFFFFFF : BitVec 64).toNat = xformMaxCount := rfl
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  unfold Func.wp brep_xform_apply_points_body
  apply wp_call_of_spec; apply hDet
  dsimp only [vals, Arg.val, brepXformMatDetSignSpec]
  refine ⟨mat, hRoM, fun kind hK hRig hMir hNot => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : kind = 0#64 := by assumption
        exact fail6_app_post (fun h => hNot.mp h0 h.1) hQ
    · ftactic => exact fail6_app_post (fun h => by have := h.2.1.1; omega) hQ
    · ftactic => exact fail5_app_post (fun h => by have := h.2.2; omega) hQ
    ftactic =>
    have hKNz : kind ≠ 0#64 := by assumption
    have hOkM : XformOrthoOk mat := by
      rcases hK with rfl | rfl | rfl
      · exact False.elim (hKNz rfl)
      · exact Or.inl (hRig.mp rfl)
      · exact Or.inr (hMir.mp rfl)
    have hMB : mat.Bounded := hOkM.elim (·.1) (·.1)
    have hCapLe : vs.length ≤ capBv.toNat := by omega
    apply wp_call_of_spec; apply hVWf
    dsimp only [vals, Arg.val, brepXformCheckVertsWfSpec]
    refine ⟨vs, rfl, hRoV, fun rcV _ hIffV => ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hNe1 : rcV ≠ 1#64 := by assumption
          exact fail6_app_post (fun h => hNe1 (hIffV.mpr h.2.1)) hQ
      ftactic =>
      have hVsWf : XformVertsWf vs := hIffV.mp (by assumption)
      rcases hRoM with ⟨_, l00, l01, l02, l10, l11, l12, l20, l21, l22, ls, ltx, lty, ltz, _, _, _⟩
      sym =>
        fsteps_nogrp; ftactic => apply wp_load64_m0 l00
        fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l01
        fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l02
        fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l10
        fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l11
        fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l12
        fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l20
        fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l21
        fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l22
        fsteps_nogrp; ftactic => apply wp_load64_xp ls
        fsteps_nogrp; ftactic => apply wp_load64_xp ltx
        fsteps_nogrp; ftactic => apply wp_load64_xp lty
        fsteps_nogrp; ftactic => apply wp_load64_xp ltz
        fsteps_nogrp
        ftactic =>
        floop_inv
          (inv := fun (i, ()) ml =>
            i.toNat ≤ vs.length ∧
            (XformVertArrayAt dstPtr ((vs.take i.toNat).map (xformApplyVert mat)) ⋆
             XformVertSlots (dstPtr + BitVec.ofNat 64 (32 * i.toNat))
               (capBv.toNat - i.toNat) ⋆ R) ml)
          (μ := fun (i, ()) => vs.length - i.toNat)
        · fjump; refine ⟨by omega, ?_⟩
          simp only [h0N, List.take_zero, List.map_nil, XformVertArrayAt, Nat.mul_zero,
            BitVec.add_zero, Nat.sub_zero]; fperm hm
        · rename_i ml ih hiLe hMem
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hiLt : i.toNat < vs.length := by omega
                have hi1Nat := bv64_add1_toNat_xp (x := i) (by omega)
                have hRoV' := xformVertRoArrayAt_frame
                  (P := XformVertArrayAt dstPtr _ ⋆ XformVertSlots _ _)
                  (by fperm hMem) (fun mR h => (hRoR mR h).2)
                have hVi := hRoV'.2 i.toNat hiLt
                rw [← bv64_mul32_xp] at hVi
                rcases hVi with ⟨_, _, _, _, lvx, lvy, lvz, _⟩
                have hOutB := xform_applyVert_in_i64 hMB (hVsWf.2 i.toNat hiLt)
                have hLenTake :
                    ((vs.take i.toNat).map (xformApplyVert mat)).length = i.toNat := by
                  rw [List.length_map, List.length_take_of_le (by omega)]
                have hMem' : (XformVertArrayAt dstPtr
                      ((vs.take i.toNat).map (xformApplyVert mat)) ⋆
                    XformVertSlots (dstPtr + BitVec.ofNat 64
                      (32 * ((vs.take i.toNat).map (xformApplyVert mat)).length))
                      (capBv.toNat - i.toNat) ⋆ R) ml := by rwa [hLenTake]
                obtain ⟨ok0, ok1, ok2, ok3, hNextMem⟩ := xformVertSlots_append_one (by omega)
                  (xformApplyVert mat (vs[i.toNat]'hiLt))
                  ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
                  ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hMem'
                rw [hLenTake] at ok0 ok1 ok2 ok3 hNextMem
                rw [← bv64_mul32_xp] at ok0 ok1 ok2 ok3 hNextMem
                have hTakeSnoc : (vs.take (i.toNat + 1)).map (xformApplyVert mat) =
                    (vs.take i.toNat).map (xformApplyVert mat) ++
                      [xformApplyVert mat (vs[i.toNat]'hiLt)] := by
                  rw [List.take_succ_eq_append_getElem hiLt, List.map_append, List.map_singleton]
                sym =>
                  fsteps_nogrp; ftactic => apply wp_load64_xp lvx
                  fsteps_nogrp; ftactic => apply wp_load64_xp lvy
                  fsteps_nogrp; ftactic => apply wp_load64_xp lvz
                  fsteps_nogrp; ftactic =>
                    simp only [bv64_ofInt_mul_xp, bv64_ofInt_add_xp]; apply wp_store64_xp ok0
                  fsteps_nogrp; ftactic =>
                    simp only [bv64_ofInt_mul_xp, bv64_ofInt_add_xp]; apply wp_store64_xp ok1
                  fsteps_nogrp; ftactic =>
                    simp only [bv64_ofInt_mul_xp, bv64_ofInt_add_xp]; apply wp_store64_xp ok2
                  fsteps_nogrp; ftactic => apply wp_store64_xp ok3
                  fsteps_nogrp
                  · ftactic => omega
                  · ftactic =>
                      refine ⟨by omega, ?_⟩
                      rw [hi1Nat, hTakeSnoc]
                      have hSub : capBv.toNat - i.toNat - 1 = capBv.toNat - (i.toNat + 1) :=
                        by omega
                      rw [hSub] at hNextMem; exact hNextMem
            · ftactic =>
                have hiEq : i.toNat = vs.length := by omega
                rw [hiEq, List.take_length] at hMem
                exact hQ.val 1#64 ml (Or.inl rfl) ⟨fun _ => ⟨hOkM, hVsWf, hCapLe⟩, fun _ => rfl⟩
                  (fun _ => hMem) (fun h => absurd rfl h)

public theorem brep_xform_apply_planes_wp (Γ : Env)
    (hDet : Γ.Has "brep_xform_mat_det_sign" brepXformMatDetSignSpec)
    (hPWf : Γ.Has "brep_xform_check_planes_wf" brepXformCheckPlanesWfSpec) :
    ∀ xs m Q X, brepXformApplyPlanesSpec xs m Q X →
      Func.wp Γ brep_xform_apply_planes.body xs m Q X := by
  dsimp [brep_xform_apply_planes]
  rintro ⟨matPtr, srcPtr, nFBv, dstPtr, capBv, instBv, ⟨⟩⟩ m Q X
    ⟨mat, pls, R, rfl, hCapLt, hm, hRoR, hQ0⟩
  have hQ : XpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoM : XformMat3RoAt matPtr mat m := xformMat3RoAt_frame hm (fun mR h => (hRoR mR h).1)
  have hRoP : XformPlaneRoArrayAt srcPtr pls m :=
    xformPlaneRoArrayAt_frame hm (fun mR h => (hRoR mR h).2)
  have hLenLt := hRoP.1
  have hLen64 := bv64_ofNat_toNat_xp (n := pls.length) (by omega)
  have hMaxN : (0x0FFFFFFF : BitVec 64).toNat = xformMaxCount := rfl
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1R : xformInI64Range 1 := by unfold xformInI64Range; omega
  unfold Func.wp brep_xform_apply_planes_body
  apply wp_call_of_spec; apply hDet
  dsimp only [vals, Arg.val, brepXformMatDetSignSpec]
  refine ⟨mat, hRoM, fun kind hK hRig hMir hNot => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : kind = 0#64 := by assumption
        exact fail6_app_post (fun h => hNot.mp h0 h.1) hQ
    · ftactic => exact fail6_app_post (fun h => by have := h.2.1.1; omega) hQ
    · ftactic => exact fail5_app_post (fun h => by have := h.2.2; omega) hQ
    ftactic =>
    have hKNz : kind ≠ 0#64 := by assumption
    have hOkM : XformOrthoOk mat := by
      rcases hK with rfl | rfl | rfl
      · exact False.elim (hKNz rfl)
      · exact Or.inl (hRig.mp rfl)
      · exact Or.inr (hMir.mp rfl)
    have hMB : mat.Bounded := hOkM.elim (·.1) (·.1)
    have hCapLe : pls.length ≤ capBv.toNat := by omega
    rcases hRoM with ⟨hInM, l00, l01, l02, l10, l11, l12, l20, l21, l22, ls, ltx, lty, ltz, _, _, _⟩
    have hsR := hInM.2.2.2.2.2.2.2.2.2.1
    sym =>
      fsteps_nogrp; ftactic => apply wp_load64_xp ls
      fsteps_nogrp
      ftactic =>
      apply wp_join_group (ts := [i64])
        (P := fun (scV, ()) m1 => m1 = m ∧ decide (scV ≠ 0#64) = decide (mat.s ≠ 1))
      · rintro _Jsc ⟨scV, ⟨⟩⟩ m1 ⟨rfl, hScEq⟩
        apply wp_call_of_spec; apply hPWf
        dsimp only [vals, Arg.val, brepXformCheckPlanesWfSpec]
        refine ⟨pls, rfl, hRoP, fun rcP _ hIffP => ?_⟩
        rw [hScEq] at hIffP
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hNe1 : rcP ≠ 1#64 := by assumption
              exact fail6_app_post (fun h => hNe1 (hIffP.mpr h.2.1)) hQ
          ftactic =>
          have hPlsWf : XformPlanesWf (decide (mat.s ≠ 1)) pls := hIffP.mp (by assumption)
          sym =>
            fsteps_nogrp; ftactic => apply wp_load64_m0 l00
            fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l01
            fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l02
            fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l10
            fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l11
            fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l12
            fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l20
            fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l21
            fsteps_nogrp; ftactic => apply wp_load64_mk (by decide) l22
            fsteps_nogrp; ftactic => apply wp_load64_xp ltx
            fsteps_nogrp; ftactic => apply wp_load64_xp lty
            fsteps_nogrp; ftactic => apply wp_load64_xp ltz
            fsteps_nogrp
            ftactic =>
            apply wp_join_group (ts := [i64])
              (P := fun (mirV, ()) m2 =>
                m2 = m1 ∧ mirV.toNat ≤ 1 ∧
                (XformOrthoRigid mat → mirV = 0#64) ∧ (XformOrthoMirror mat → mirV = 1#64))
            · rintro _Jmir ⟨mirV, ⟨⟩⟩ m2 ⟨rfl, hMirLe, hMirR, hMirM⟩
              let mirN := mirV.toNat
              have hMirBv : mirV = BitVec.ofNat 64 mirN := (bv64_ofNat_toNat_eq_xp mirV).symm
              floop_inv
                (inv := fun (i, ()) ml =>
                  i.toNat ≤ pls.length ∧
                  (XformPlaneArrayAt dstPtr
                    ((pls.take i.toNat).map (xformApplyPlane mat instBv.toNat mirN)) ⋆
                   XformPlaneSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat))
                     (capBv.toNat - i.toNat) ⋆ R) ml)
                (μ := fun (i, ()) => pls.length - i.toNat)
              · fjump; refine ⟨by omega, ?_⟩
                simp only [h0N, List.take_zero, List.map_nil, XformPlaneArrayAt, Nat.mul_zero,
                  BitVec.add_zero, Nat.sub_zero]; fperm hm
              · rename_i ml ih hiLe hMem
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hiLt : i.toNat < pls.length := by omega
                      have hi1Nat := bv64_add1_toNat_xp (x := i) (by omega)
                      have hRoP' := xformPlaneRoArrayAt_frame
                        (P := XformPlaneArrayAt dstPtr _ ⋆ XformPlaneSlots _ _)
                        (by fperm hMem) (fun mR h => (hRoR mR h).2)
                      have hPi := hRoP'.2 i.toNat hiLt
                      rw [← bv64_mul64_xp] at hPi
                      rcases hPi with
                        ⟨_, _, _, _, _, _, hSfidLt, _, lpa, lpb, lpc, lpd, _, _, lsf, _⟩
                      have hOutB := xform_applyPlane_in_i64 hMB
                        (hPlsWf.2 i.toNat hiLt) instBv.toNat mirN
                      have hLenTake : ((pls.take i.toNat).map
                          (xformApplyPlane mat instBv.toNat mirN)).length = i.toNat := by
                        rw [List.length_map, List.length_take_of_le (by omega)]
                      have hMem' : (XformPlaneArrayAt dstPtr ((pls.take i.toNat).map
                            (xformApplyPlane mat instBv.toNat mirN)) ⋆
                          XformPlaneSlots (dstPtr + BitVec.ofNat 64
                            (64 * ((pls.take i.toNat).map
                              (xformApplyPlane mat instBv.toNat mirN)).length))
                            (capBv.toNat - i.toNat) ⋆ R) ml := by rwa [hLenTake]
                      obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hNextMem⟩ :=
                        xformPlaneSlots_append_one (by omega)
                          (xformApplyPlane mat instBv.toNat mirN (pls[i.toNat]'hiLt))
                          ⟨hOutB.1, hOutB.2.1⟩ ⟨hOutB.2.2.1, hOutB.2.2.2.1⟩
                          ⟨hOutB.2.2.2.2.1, hOutB.2.2.2.2.2.1⟩
                          ⟨hOutB.2.2.2.2.2.2.1, hOutB.2.2.2.2.2.2.2.1⟩
                          ⟨hOutB.2.2.2.2.2.2.2.2.1, hOutB.2.2.2.2.2.2.2.2.2⟩
                          instBv.isLt hSfidLt mirV.isLt hMem'
                      rw [hLenTake] at ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 hNextMem
                      rw [← bv64_mul64_xp] at ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 hNextMem
                      have hTakeSnoc : (pls.take (i.toNat + 1)).map
                          (xformApplyPlane mat instBv.toNat mirN) =
                          (pls.take i.toNat).map (xformApplyPlane mat instBv.toNat mirN) ++
                            [xformApplyPlane mat instBv.toNat mirN (pls[i.toNat]'hiLt)] := by
                        rw [List.take_succ_eq_append_getElem hiLt, List.map_append,
                          List.map_singleton]
                      sym =>
                        fsteps_nogrp; ftactic => apply wp_load64_xp lpa
                        fsteps_nogrp; ftactic => apply wp_load64_xp lpb
                        fsteps_nogrp; ftactic => apply wp_load64_xp lpc
                        fsteps_nogrp; ftactic => apply wp_load64_xp lpd
                        fsteps_nogrp; ftactic => apply wp_load64_xp lsf
                        fsteps_nogrp; ftactic =>
                          simp only [bv64_ofInt_mul_xp, bv64_ofInt_add_xp, bv64_ofInt_sub_xp]
                          apply wp_store64_xp ok0
                        fsteps_nogrp; ftactic => apply wp_store64_xp ok1
                        fsteps_nogrp; ftactic => apply wp_store64_xp ok2
                        fsteps_nogrp; ftactic => apply wp_store64_xp ok3
                        fsteps_nogrp; ftactic => apply wp_store64_xp ok4
                        fsteps_nogrp; ftactic =>
                          rw [show instBv = BitVec.ofNat 64 instBv.toNat from
                            (bv64_ofNat_toNat_eq_xp instBv).symm]
                          apply wp_store64_xp ok5
                        fsteps_nogrp; ftactic => apply wp_store64_xp ok6
                        fsteps_nogrp; ftactic => rw [hMirBv]; apply wp_store64_xp ok7
                        fsteps_nogrp
                        · ftactic => omega
                        · ftactic =>
                            refine ⟨by omega, ?_⟩
                            rw [hi1Nat, hTakeSnoc]
                            have hSub : capBv.toNat - i.toNat - 1 = capBv.toNat - (i.toNat + 1) :=
                              by omega
                            rw [hSub] at hNextMem; exact hNextMem
                  · ftactic =>
                      have hiEq : i.toNat = pls.length := by omega
                      rw [hiEq, List.take_length] at hMem
                      exact hQ.val 1#64 ml (Or.inl rfl)
                        ⟨fun _ => ⟨hOkM, hPlsWf, hCapLe⟩, fun _ => rfl⟩
                        (fun _ => ⟨mirN, fun hR => by have := hMirR hR; simp [mirN, this],
                          fun hM => by have := hMirM hM; simp [mirN, this], hMem⟩)
                        (fun h => absurd rfl h)
            · intro _Jmir _hJmir
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hK2 : kind = 2#64 := by assumption
                    have hMirM := hMir.mp hK2
                    have hNR := fun h => xform_ortho_rigid_mirror_disjoint ⟨h, hMirM⟩
                    exact ⟨rfl, by decide, fun h => False.elim (hNR h), fun _ => rfl⟩
                · ftactic =>
                    have hKNe2 : kind ≠ 2#64 := by assumption
                    have hK1 : kind = 1#64 := by rcases hK with rfl | rfl | rfl <;> simp_all
                    have hRigM := hRig.mp hK1
                    have hNM := fun h => xform_ortho_rigid_mirror_disjoint ⟨hRigM, h⟩
                    exact ⟨rfl, by decide, fun _ => rfl, fun h => False.elim (hNM h)⟩
      · intro _Jsc _hJsc
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hSNe1 : BitVec.ofInt 64 mat.s ≠ 1#64 := by assumption
              have hne : mat.s ≠ 1 := fun h => hSNe1 ((bv64_ofInt_eq_iff_xp hsR h1R).mpr h)
              exact ⟨rfl, by simp [hne]⟩
          · ftactic =>
              have hSEq1 : BitVec.ofInt 64 mat.s = 1#64 := by assumption
              have heq : mat.s = 1 := (bv64_ofInt_eq_iff_xp hsR h1R).mp hSEq1
              exact ⟨rfl, by simp [heq]⟩

/-! ## 5. `<= std3` Compile-Time Axiom Guards (`100%` of Public Decls) -/

#assert_std3 XpHoldQ
#assert_std3 wp_load64_xp
#assert_std3 wp_store64_xp
#assert_std3 bv64_ofNat_toNat_xp
#assert_std3 bv64_add1_toNat_xp
#assert_std3 bv64_mul32_xp
#assert_std3 bv64_mul64_xp
#assert_std3 bv64_mul128_xp
#assert_std3 bv64_ofInt_toInt_xp
#assert_std3 bv64_ofInt_eq_iff_xp
#assert_std3 bv64_ofInt_mul_xp
#assert_std3 bv64_ofInt_add_xp
#assert_std3 bv64_ofInt_sub_xp
#assert_std3 bv64_ofInt_toInt_eq_xp
#assert_std3 bv64_ofNat_toNat_eq_xp
#assert_std3 bv64_ofNat_eq_ofInt_xp
#assert_std3 bv64_coord_ok_xp
#assert_std3 bv64_coord_fail_xp
#assert_std3 bv64_bv_coord_ok_xp
#assert_std3 bv64_bv_coord_fail_xp
#assert_std3 bv64_or3_eq_zero_iff_xp
#assert_std3 fail6_iff_xp
#assert_std3 fail5_iff_xp
#assert_std3 array64_eight_eq_xp
#assert_std3 xformMat3RoAt_frame
#assert_std3 xformVertRoArrayAt_frame
#assert_std3 xformPlaneRoArrayAt_frame
#assert_std3 xformVertArrayAt_append
#assert_std3 xformVertSlots_split_add
#assert_std3 xformVertSlots_append_one
#assert_std3 xformPlaneArrayAt_append
#assert_std3 xformPlaneSlots_split_add
#assert_std3 xformPlaneSlots_append_one
#assert_std3 brep_xform_mat_det_sign_wp
#assert_std3 brep_xform_check_ortho_mat_wp
#assert_std3 brep_xform_make_cayley_rot_z_wp
#assert_std3 brep_xform_make_cayley_quat_wp
#assert_std3 brep_xform_make_mirror_plane_wp
#assert_std3 brep_xform_compose_mat_wp
#assert_std3 brep_xform_check_verts_wf_wp
#assert_std3 brep_xform_check_planes_wf_wp
#assert_std3 brep_xform_apply_points_wp
#assert_std3 brep_xform_apply_planes_wp

end LeanQbe.T.Examples.BRep.Proofs
