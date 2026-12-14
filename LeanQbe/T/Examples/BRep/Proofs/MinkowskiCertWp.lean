/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.MinkowskiCert
public import LeanQbe.T.Examples.BRep.Spec.MinkowskiCert
public import LeanQbe.T.Examples.BRep.Proofs.MinkowskiCertMath
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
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
import Init.Omega

/-!
# FrameCalc V2.8 WP Proofs & Closed `QbeUnit` for Phase-2 `MinkowskiCert`
  (`BRep/Proofs/MinkowskiCertWp.lean`)

Complete `<= std3`, `0 sorry`, `0` externs, `0` `maxHeartbeats` overrides verification of
`BRep/Src/MinkowskiCert.lean`:
* `brep_mink_check_offset_plane_wp` (fn 1)
* `brep_mink_check_cyl_edge_wp` (fn 2)
* `brep_mink_check_sphere_corner_wp` (fn 3)
* `brep_check_minkowski_offset_wp` (fn 4)
* `brep_mink_check_bounds_monotone_wp` (fn 5)
* Closed `brepMinkowskiCertSegCert`, `brepMinkowskiCertMod_ok`, and
  `brepMinkowskiCertUnit : QbeUnit` (dual-arch `Amd64` + `Arm64` `Realization byteSem`-ready!).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.MinkowskiCert
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Load, Pointer, & Signed-Range Helpers -/

private theorem wp_load32_mc {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_load64_mc {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_step_add_load64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p off v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 (p + off) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (ts := [i64]) ⟨.add i64, (.var p, .imm off, ())⟩
      fun r => .load i64 (.var r.1) k) m := ⟨v, h, hk⟩

private theorem wp_step_add_load32_sext {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {p off : BitVec 64} {v : BitVec 32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (h : loadVal m i32 (p + off) = some v)
    (hk : wp Γ Q X (k (BitVec.signExtend 64 v, ())) m) :
    wp Γ Q X (.let_ (ts := [i64]) ⟨.add i64, (.var p, .imm off, ())⟩
      fun r => .load i32 (.var r.1)
        fun w => .let_ (ts := [i64]) ⟨.sext 32 64, (.var w, ())⟩ k) m := ⟨v, h, hk⟩

private theorem bv32_zext64_toNat_mc (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_mul128_eq (base i : BitVec 64) :
    base + i * (128 : BitVec 64) = base + BitVec.ofNat 64 (128 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem ptr_add_const (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.add_mod_mod, Nat.mod_add_mod]

private theorem pos_range_ok_of_not_ge {x : BitVec 64} {B : Nat} (hB : B < 2 ^ 62)
    (h : ¬ (BitVec.ofNat 64 B).toNat ≤ (2 ^ 64 - (1#64 : BitVec 64).toNat + x.toNat) % 2 ^ 64) :
    1 ≤ x.toInt ∧ x.toInt ≤ (B : Int) := by
  refine (bv64_pos_range_check_iff x hB).mp ?_
  rw [BitVec.toNat_sub]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  omega

private theorem not_pos_range_of_ge {x : BitVec 64} {B : Nat} (hB : B < 2 ^ 62)
    (h : (BitVec.ofNat 64 B).toNat ≤ (2 ^ 64 - (1#64 : BitVec 64).toNat + x.toNat) % 2 ^ 64) :
    ¬ (1 ≤ x.toInt ∧ x.toInt ≤ (B : Int)) := by
  intro hin
  have hlt := (bv64_pos_range_check_iff x hB).mpr hin
  rw [BitVec.toNat_sub] at hlt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  omega

private theorem sym_range_ok_of_not_gt {x : BitVec 64} {B : Nat} (hB : 2 * B < 2 ^ 62)
    (h : ¬ (BitVec.ofNat 64 (2 * B)).toNat < (x.toNat + (BitVec.ofNat 64 B).toNat) % 2 ^ 64) :
    -(B : Int) ≤ x.toInt ∧ x.toInt ≤ (B : Int) := by
  refine (bv64_sym_range_check_iff x hB).mp ?_
  rw [BitVec.toNat_add]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  omega

private theorem not_sym_range_of_gt {x : BitVec 64} {B : Nat} (hB : 2 * B < 2 ^ 62)
    (h : (BitVec.ofNat 64 (2 * B)).toNat < (x.toNat + (BitVec.ofNat 64 B).toNat) % 2 ^ 64) :
    ¬ (-(B : Int) ≤ x.toInt ∧ x.toInt ≤ (B : Int)) := by
  intro hin
  have hle := (bv64_sym_range_check_iff x hB).mpr hin
  rw [BitVec.toNat_add] at hle
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  omega

private theorem mink_r32_ok {v : Int} (hv : inI32Range v)
    (h : ¬ BitVec.toNat 16384#64 ≤
      (2 ^ 64 - BitVec.toNat 1#64 + (BitVec.signExtend 64 (BitVec.ofInt 32 v)).toNat) % 2 ^ 64) :
    inMinkPosRadius (BitVec.signExtend 64 (BitVec.ofInt 32 v)).toInt ∧ inMinkPosRadius v := by
  have h1 := pos_range_ok_of_not_ge (B := 16384) (by decide) h
  have he := bv32_sext64_ofInt_toInt hv
  exact ⟨h1, by rwa [← he]⟩

private theorem mink_r32_fail {v : Int} (hv : inI32Range v)
    (h : BitVec.toNat 16384#64 ≤
      (2 ^ 64 - BitVec.toNat 1#64 + (BitVec.signExtend 64 (BitVec.ofInt 32 v)).toNat) % 2 ^ 64) :
    ¬ inMinkPosRadius v := by
  rw [← bv32_sext64_ofInt_toInt hv]
  exact not_pos_range_of_ge (B := 16384) (by decide) h

private theorem mink_c64_ok {v : Int} (hv : inI64Range v)
    (h : ¬ BitVec.toNat 32768#64 < ((BitVec.ofInt 64 v).toNat + BitVec.toNat 16384#64) % 2 ^ 64) :
    inMinkCoord (BitVec.ofInt 64 v).toInt ∧ inMinkCoord v := by
  have h1 := sym_range_ok_of_not_gt (B := 16384) (by decide) h
  have he := bv64_ofInt_toInt hv
  exact ⟨h1, by rwa [← he]⟩

private theorem mink_c64_fail {v : Int} (hv : inI64Range v)
    (h : BitVec.toNat 32768#64 < ((BitVec.ofInt 64 v).toNat + BitVec.toNat 16384#64) % 2 ^ 64) :
    ¬ inMinkCoord v := by
  rw [← bv64_ofInt_toInt hv]
  exact not_sym_range_of_gt (B := 16384) (by decide) h

private theorem mink_aabb_r_ok {v : Int} (hv : inI64Range v)
    (h : ¬ BitVec.toNat 1152921504606846976#64 ≤
      (2 ^ 64 - BitVec.toNat 1#64 + (BitVec.ofInt 64 v).toNat) % 2 ^ 64) :
    inMinkAabbRadius (BitVec.ofInt 64 v).toInt ∧ inMinkAabbRadius v := by
  have h1 := pos_range_ok_of_not_ge (B := 1152921504606846976) (by decide) h
  have he := bv64_ofInt_toInt hv
  exact ⟨h1, by rwa [← he]⟩

private theorem mink_aabb_r_fail {v : Int} (hv : inI64Range v)
    (h : BitVec.toNat 1152921504606846976#64 ≤
      (2 ^ 64 - BitVec.toNat 1#64 + (BitVec.ofInt 64 v).toNat) % 2 ^ 64) :
    ¬ inMinkAabbRadius v := by
  rw [← bv64_ofInt_toInt hv]
  exact not_pos_range_of_ge (B := 1152921504606846976) (by decide) h

private theorem mink_aabb_c_ok {v : Int} (hv : inI64Range v)
    (h : ¬ BitVec.toNat 2305843009213693952#64 <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat 1152921504606846976#64) % 2 ^ 64) :
    inMinkAabbCoord (BitVec.ofInt 64 v).toInt ∧ inMinkAabbCoord v := by
  have h1 := sym_range_ok_of_not_gt (B := 1152921504606846976) (by decide) h
  have he := bv64_ofInt_toInt hv
  exact ⟨h1, by rwa [← he]⟩

private theorem mink_aabb_c_fail {v : Int} (hv : inI64Range v)
    (h : BitVec.toNat 2305843009213693952#64 <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat 1152921504606846976#64) % 2 ^ 64) :
    ¬ inMinkAabbCoord v := by
  rw [← bv64_ofInt_toInt hv]
  exact not_sym_range_of_gt (B := 1152921504606846976) (by decide) h

private theorem bv64_sle_zero_true_iff (x : BitVec 64) :
    x.sle 0#64 = true ↔ x.toInt ≤ 0 := by
  rw [BitVec.sle_eq_decide]; simp [BitVec.toInt_zero]

private theorem bv64_sle_zero_false_iff (x : BitVec 64) :
    x.sle 0#64 = false ↔ 0 < x.toInt := by
  rw [BitVec.sle_eq_decide]; simp [BitVec.toInt_zero]

private theorem bv64_sle_true_iff (a b : BitVec 64) :
    a.sle b = true ↔ a.toInt ≤ b.toInt := by
  rw [BitVec.sle_eq_decide]; simp

private theorem bv64_sle_false_iff (a b : BitVec 64) :
    a.sle b = false ↔ b.toInt < a.toInt := by
  rw [BitVec.sle_eq_decide]; simp

private theorem bv64_slt_true_iff (a b : BitVec 64) :
    a.slt b = true ↔ a.toInt < b.toInt := by
  rw [BitVec.slt_eq_decide]; simp

private theorem bv64_slt_false_iff (a b : BitVec 64) :
    a.slt b = false ↔ b.toInt ≤ a.toInt := by
  rw [BitVec.slt_eq_decide]; simp

private theorem minkOffsetCertAt_loads {p : BitVec 64} {c : MinkOffsetCertModel} {m : Mem 64}
    (h : MinkOffsetCertAt p c m) :
    c.kind < 2 ^ 32 ∧ inI32Range c.rNum ∧ inI32Range c.rDen ∧
    inI64Range c.d0 ∧ inI64Range c.d1 ∧
    inI64Range c.n.x ∧ inI64Range c.n.y ∧ inI64Range c.n.z ∧
    inI64Range c.a.x ∧ inI64Range c.a.y ∧ inI64Range c.a.z ∧
    inI64Range c.d.x ∧ inI64Range c.d.y ∧ inI64Range c.d.z ∧
    inI64Range c.p.x ∧ inI64Range c.p.y ∧ inI64Range c.p.z ∧
    loadVal m i32 p = some (BitVec.ofNat 32 c.kind) ∧
    loadVal m i32 (p + 8#64) = some (BitVec.ofInt 32 c.rNum) ∧
    loadVal m i32 (p + 12#64) = some (BitVec.ofInt 32 c.rDen) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 c.d0) ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 c.d1) ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 c.n.x) ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 c.n.y) ∧
    loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 c.n.z) ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 c.a.x) ∧
    loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 c.a.y) ∧
    loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 c.a.z) ∧
    loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 c.d.x) ∧
    loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 c.d.y) ∧
    loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 c.d.z) ∧
    loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 c.p.x) ∧
    loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 c.p.y) ∧
    loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 c.p.z) := by
  rcases h with ⟨hk, _, hrn, hrd, hd0, hd1, lk, _, lrn, lrd, ld0, ld1,
    ⟨hnx, hny, hnz, lnx, lny, lnz⟩,
    ⟨hax, hay, haz, lax, lay, laz⟩,
    ⟨hdx, hdy, hdz, ldx, ldy, ldz⟩,
    ⟨hpx, hpy, hpz, lpx, lpy, lpz⟩⟩
  have h40 : p + 32#64 + 8#64 = p + 40#64 := ptr_add_const p 32 8
  have h48 : p + 32#64 + 16#64 = p + 48#64 := ptr_add_const p 32 16
  have h64 : p + 56#64 + 8#64 = p + 64#64 := ptr_add_const p 56 8
  have h72 : p + 56#64 + 16#64 = p + 72#64 := ptr_add_const p 56 16
  have h88 : p + 80#64 + 8#64 = p + 88#64 := ptr_add_const p 80 8
  have h96 : p + 80#64 + 16#64 = p + 96#64 := ptr_add_const p 80 16
  have h112 : p + 104#64 + 8#64 = p + 112#64 := ptr_add_const p 104 8
  have h120 : p + 104#64 + 16#64 = p + 120#64 := ptr_add_const p 104 16
  rw [h40] at lny; rw [h48] at lnz
  rw [h64] at lay; rw [h72] at laz
  rw [h88] at ldy; rw [h96] at ldz
  rw [h112] at lpy; rw [h120] at lpz
  exact ⟨hk, hrn, hrd, hd0, hd1, hnx, hny, hnz, hax, hay, haz, hdx, hdy, hdz, hpx, hpy, hpz,
    lk, lrn, lrd, ld0, ld1, lnx, lny, lnz, lax, lay, laz, ldx, ldy, ldz, lpx, lpy, lpz⟩

private theorem vec3I64At_axis_load {p : BitVec 64} {v : Vec3Z} {m : Mem 64}
    (hv : Vec3I64At p v m) (k : BitVec 64) (hk : k.toNat < 3) :
    inI64Range (v.axis k.toNat) ∧
    loadVal m i64 (p + k * (8 : BitVec 64)) = some (BitVec.ofInt 64 (v.axis k.toNat)) := by
  rcases hv with ⟨hx, hy, hz, lx, ly, lz⟩
  rcases (by omega : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2) with h0 | h1 | h2
  · have hk0 : k = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
    subst hk0; simpa [Vec3Z.axis] using ⟨hx, lx⟩
  · have hk1 : k = 1#64 := BitVec.eq_of_toNat_eq (by simpa using h1)
    subst hk1; simpa [Vec3Z.axis] using ⟨hy, ly⟩
  · have hk2 : k = 2#64 := BitVec.eq_of_toNat_eq (by simpa using h2)
    subst hk2; simpa [Vec3Z.axis] using ⟨hz, lz⟩

/-! ## 2. `brep_mink_check_offset_plane_wp` (`1`) -/

public theorem brep_mink_check_offset_plane_wp (Γ : Env) :
    ∀ xs m Q X, brepMinkCheckOffsetPlaneSpec xs m Q X →
      Func.wp Γ brep_mink_check_offset_plane.body xs m Q X := by
  dsimp [brep_mink_check_offset_plane]
  rintro ⟨cPtr, ⟨⟩⟩ m Q X ⟨c, hC, hQ⟩
  obtain ⟨_, hrn, hrd, hd0, hd1, hnx, hny, hnz, _, _, _, _, _, _, _, _, _,
    _, lrn, lrd, ld0, ld1, lnx, lny, lnz, _, _, _, _, _, _, _, _, _⟩ := minkOffsetCertAt_loads hC
  have hQ0 : ¬ OffsetPlaneCertOk c → Q (0#64, ()) m := fun hneg =>
    hQ 0#64 (Or.inl rfl) ⟨fun h => absurd h (by decide), fun h => absurd h hneg⟩
  have hQ1 : OffsetPlaneCertOk c → Q (1#64, ()) m := fun hok =>
    hQ 1#64 (Or.inr rfl) ⟨fun _ => hok, fun _ => rfl⟩
  clear hQ
  unfold Func.wp brep_mink_check_offset_plane_body
  apply wp_step_add_load32_sext lrn
  apply wp_step_add_load32_sext lrd
  apply wp_step_add_load64 lnx
  apply wp_step_add_load64 lny
  apply wp_step_add_load64 lnz
  apply wp_step_add_load64 ld0
  apply wp_step_add_load64 ld1
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ0 fun h => mink_r32_fail hrn hc h.1
    · ftactic => exact hQ0 fun h => mink_r32_fail hrd hc h.2.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hnx hc h.2.2.1.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hny hc h.2.2.1.2.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hnz hc h.2.2.1.2.2
    · ftactic => exact hQ0 fun h => mink_c64_fail hd0 hc h.2.2.2.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hd1 hc h.2.2.2.2.1
    · ftactic =>
        rename_i brn brd bnx bny bnz bd0 bd1
        have ⟨brnV, _⟩ := mink_r32_ok hrn brn
        have ⟨brdV, _⟩ := mink_r32_ok hrd brd
        have ⟨bnxV, _⟩ := mink_c64_ok hnx bnx
        have ⟨bnyV, _⟩ := mink_c64_ok hny bny
        have ⟨bnzV, _⟩ := mink_c64_ok hnz bnz
        have ⟨bd0V, _⟩ := mink_c64_ok hd0 bd0
        have ⟨bd1V, _⟩ := mink_c64_ok hd1 bd1
        obtain ⟨hn2Eq, _, _, _⟩ := bv64_offset_plane_eq_iff brnV brdV bnxV bnyV bnzV bd0V bd1V
        have hle := (bv64_sle_zero_true_iff _).mp hc
        rw [hn2Eq, bv64_ofInt_toInt hnx, bv64_ofInt_toInt hny, bv64_ofInt_toInt hnz] at hle
        exact hQ0 fun h => by
          have hpos := h.2.2.2.2.2.2.2.1
          unfold vec3NormSq vec3Dot at hpos; omega
    · ftactic =>
        rename_i brn brd bnx bny bnz bd0 bd1 _hn2
        have ⟨brnV, _⟩ := mink_r32_ok hrn brn
        have ⟨brdV, _⟩ := mink_r32_ok hrd brd
        have ⟨bnxV, _⟩ := mink_c64_ok hnx bnx
        have ⟨bnyV, _⟩ := mink_c64_ok hny bny
        have ⟨bnzV, _⟩ := mink_c64_ok hnz bnz
        have ⟨bd0V, _⟩ := mink_c64_ok hd0 bd0
        have ⟨bd1V, _⟩ := mink_c64_ok hd1 bd1
        obtain ⟨_, hddEq, _, _⟩ := bv64_offset_plane_eq_iff brnV brdV bnxV bnyV bnzV bd0V bd1V
        have hle := (bv64_sle_zero_true_iff _).mp hc
        rw [hddEq, bv64_ofInt_toInt hd1, bv64_ofInt_toInt hd0] at hle
        exact hQ0 fun h => by
          have hlt := h.2.2.2.2.2.2.2.2.1; omega
    · ftactic =>
        rename_i brn brd bnx bny bnz bd0 bd1 _hn2 _hdd
        have ⟨brnV, _⟩ := mink_r32_ok hrn brn
        have ⟨brdV, _⟩ := mink_r32_ok hrd brd
        have ⟨bnxV, _⟩ := mink_c64_ok hnx bnx
        have ⟨bnyV, _⟩ := mink_c64_ok hny bny
        have ⟨bnzV, _⟩ := mink_c64_ok hnz bnz
        have ⟨bd0V, _⟩ := mink_c64_ok hd0 bd0
        have ⟨bd1V, _⟩ := mink_c64_ok hd1 bd1
        obtain ⟨_, _, hlhs, hrhs⟩ := bv64_offset_plane_eq_iff brnV brdV bnxV bnyV bnzV bd0V bd1V
        exact hQ0 fun h => hc ((bv64_eq_iff_toInt_eq _ _).mpr (by
          rw [hlhs, hrhs, bv32_sext64_ofInt_toInt hrn, bv32_sext64_ofInt_toInt hrd,
            bv64_ofInt_toInt hnx, bv64_ofInt_toInt hny, bv64_ofInt_toInt hnz,
            bv64_ofInt_toInt hd0, bv64_ofInt_toInt hd1]
          exact h.2.2.2.2.2.2.2.2.2))
    · ftactic =>
        rename_i brn brd bnx bny bnz bd0 bd1 hn2 hdd
        have ⟨brnV, brnI⟩ := mink_r32_ok hrn brn
        have ⟨brdV, brdI⟩ := mink_r32_ok hrd brd
        have ⟨bnxV, bnxI⟩ := mink_c64_ok hnx bnx
        have ⟨bnyV, bnyI⟩ := mink_c64_ok hny bny
        have ⟨bnzV, bnzI⟩ := mink_c64_ok hnz bnz
        have ⟨bd0V, bd0I⟩ := mink_c64_ok hd0 bd0
        have ⟨bd1V, bd1I⟩ := mink_c64_ok hd1 bd1
        obtain ⟨hn2Eq, hddEq, hlhs, hrhs⟩ :=
          bv64_offset_plane_eq_iff brnV brdV bnxV bnyV bnzV bd0V bd1V
        have hn2Pos := (bv64_sle_zero_false_iff _).mp hn2
        rw [hn2Eq, bv64_ofInt_toInt hnx, bv64_ofInt_toInt hny, bv64_ofInt_toInt hnz] at hn2Pos
        have hddPos := (bv64_sle_zero_false_iff _).mp hdd
        rw [hddEq, bv64_ofInt_toInt hd1, bv64_ofInt_toInt hd0] at hddPos
        have heqI := (bv64_eq_iff_toInt_eq _ _).mp hc
        rw [hlhs, hrhs, bv32_sext64_ofInt_toInt hrn, bv32_sext64_ofInt_toInt hrd,
          bv64_ofInt_toInt hnx, bv64_ofInt_toInt hny, bv64_ofInt_toInt hnz,
          bv64_ofInt_toInt hd0, bv64_ofInt_toInt hd1] at heqI
        exact hQ1 ⟨brnI, brdI, ⟨bnxI, bnyI, bnzI⟩, bd0I, bd1I,
          by unfold inMinkPosRadius at brnI; omega,
          by unfold inMinkPosRadius at brdI; omega,
          hn2Pos, by omega, heqI⟩

#assert_std3 brep_mink_check_offset_plane_wp

/-! ## 3. `brep_mink_check_cyl_edge_wp` (`2`) -/

public theorem brep_mink_check_cyl_edge_wp (Γ : Env) :
    ∀ xs m Q X, brepMinkCheckCylEdgeSpec xs m Q X →
      Func.wp Γ brep_mink_check_cyl_edge.body xs m Q X := by
  dsimp [brep_mink_check_cyl_edge]
  rintro ⟨cPtr, ⟨⟩⟩ m Q X ⟨c, hC, hQ⟩
  obtain ⟨_, hrn, hrd, _, _, hnx, hny, hnz, hax, hay, haz, hdx, hdy, hdz, hpx, hpy, hpz,
    _, lrn, lrd, _, _, lnx, lny, lnz, lax, lay, laz, ldx, ldy, ldz, lpx, lpy, lpz⟩ :=
    minkOffsetCertAt_loads hC
  have hQ0 : ¬ CylEdgeCertOk c → Q (0#64, ()) m := fun hneg =>
    hQ 0#64 (Or.inl rfl) ⟨fun h => absurd h (by decide), fun h => absurd h hneg⟩
  have hQ1 : CylEdgeCertOk c → Q (1#64, ()) m := fun hok =>
    hQ 1#64 (Or.inr rfl) ⟨fun _ => hok, fun _ => rfl⟩
  clear hQ
  unfold Func.wp brep_mink_check_cyl_edge_body
  apply wp_step_add_load32_sext lrn
  apply wp_step_add_load32_sext lrd
  apply wp_step_add_load64 lax
  apply wp_step_add_load64 lay
  apply wp_step_add_load64 laz
  apply wp_step_add_load64 ldx
  apply wp_step_add_load64 ldy
  apply wp_step_add_load64 ldz
  apply wp_step_add_load64 lpx
  apply wp_step_add_load64 lpy
  apply wp_step_add_load64 lpz
  apply wp_step_add_load64 lnx
  apply wp_step_add_load64 lny
  apply wp_step_add_load64 lnz
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ0 fun h => mink_r32_fail hrn hc h.1
    · ftactic => exact hQ0 fun h => mink_r32_fail hrd hc h.2.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hax hc h.2.2.1.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hay hc h.2.2.1.2.1
    · ftactic => exact hQ0 fun h => mink_c64_fail haz hc h.2.2.1.2.2
    · ftactic => exact hQ0 fun h => mink_c64_fail hdx hc h.2.2.2.1.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hdy hc h.2.2.2.1.2.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hdz hc h.2.2.2.1.2.2
    · ftactic => exact hQ0 fun h => mink_c64_fail hpx hc h.2.2.2.2.1.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hpy hc h.2.2.2.2.1.2.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hpz hc h.2.2.2.2.1.2.2
    · ftactic => exact hQ0 fun h => mink_c64_fail hnx hc h.2.2.2.2.2.1.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hny hc h.2.2.2.2.2.1.2.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hnz hc h.2.2.2.2.2.1.2.2
    · ftactic =>
        rename_i _brn _brd _bax _bay _baz bdx bdy bdz _bpx _bpy _bpz _bnx _bny _bnz
        have ⟨bdxV, _⟩ := mink_c64_ok hdx bdx
        have ⟨bdyV, _⟩ := mink_c64_ok hdy bdy
        have ⟨bdzV, _⟩ := mink_c64_ok hdz bdz
        obtain ⟨hd2Eq, _, _⟩ := bv64_vec3_normSq_coord_toInt bdxV bdyV bdzV
        have hle := (bv64_sle_zero_true_iff _).mp hc
        rw [hd2Eq, bv64_ofInt_toInt hdx, bv64_ofInt_toInt hdy, bv64_ofInt_toInt hdz] at hle
        exact hQ0 fun h => by
          have hpos := h.2.2.2.2.2.2.2.2.1; unfold vec3NormSq vec3Dot at hpos; omega
    · ftactic =>
        rename_i _brn _brd _bax _bay _baz _bdx _bdy _bdz _bpx _bpy _bpz bnx bny bnz _hd2
        have ⟨bnxV, _⟩ := mink_c64_ok hnx bnx
        have ⟨bnyV, _⟩ := mink_c64_ok hny bny
        have ⟨bnzV, _⟩ := mink_c64_ok hnz bnz
        obtain ⟨hn2Eq, _, _⟩ := bv64_vec3_normSq_coord_toInt bnxV bnyV bnzV
        have hle := (bv64_sle_zero_true_iff _).mp hc
        rw [hn2Eq, bv64_ofInt_toInt hnx, bv64_ofInt_toInt hny, bv64_ofInt_toInt hnz] at hle
        exact hQ0 fun h => by
          have hpos := h.2.2.2.2.2.2.2.2.2.1; unfold vec3NormSq vec3Dot at hpos; omega
    · ftactic =>
        rename_i _brn _brd bax bay baz bdx bdy bdz bpx bpy bpz _bnx _bny _bnz _hd2 _hn2
        have ⟨baxV, _⟩ := mink_c64_ok hax bax
        have ⟨bayV, _⟩ := mink_c64_ok hay bay
        have ⟨bazV, _⟩ := mink_c64_ok haz baz
        have ⟨bdxV, _⟩ := mink_c64_ok hdx bdx
        have ⟨bdyV, _⟩ := mink_c64_ok hdy bdy
        have ⟨bdzV, _⟩ := mink_c64_ok hdz bdz
        have ⟨bpxV, _⟩ := mink_c64_ok hpx bpx
        have ⟨bpyV, _⟩ := mink_c64_ok hpy bpy
        have ⟨bpzV, _⟩ := mink_c64_ok hpz bpz
        obtain ⟨_, _, _, hudEq⟩ :=
          bv64_diff_dot_toInt bpxV bpyV bpzV baxV bayV bazV bdxV bdyV bdzV
        exact hQ0 fun h => hc ((bv64_eq_iff_toInt_eq _ _).mpr (by
          rw [hudEq, BitVec.toInt_zero, bv64_ofInt_toInt hpx, bv64_ofInt_toInt hpy,
            bv64_ofInt_toInt hpz, bv64_ofInt_toInt hax, bv64_ofInt_toInt hay,
            bv64_ofInt_toInt haz, bv64_ofInt_toInt hdx, bv64_ofInt_toInt hdy,
            bv64_ofInt_toInt hdz]
          exact h.2.2.2.2.2.2.2.2.2.2.1))
    · ftactic =>
        rename_i brn brd bax bay baz _bdx _bdy _bdz bpx bpy bpz _bnx _bny _bnz _hd2 _hn2 _hud
        have ⟨brnV, _⟩ := mink_r32_ok hrn brn
        have ⟨brdV, _⟩ := mink_r32_ok hrd brd
        have ⟨baxV, _⟩ := mink_c64_ok hax bax
        have ⟨bayV, _⟩ := mink_c64_ok hay bay
        have ⟨bazV, _⟩ := mink_c64_ok haz baz
        have ⟨bpxV, _⟩ := mink_c64_ok hpx bpx
        have ⟨bpyV, _⟩ := mink_c64_ok hpy bpy
        have ⟨bpzV, _⟩ := mink_c64_ok hpz bpz
        obtain ⟨hlhs, hrhs⟩ :=
          bv64_diff_rad_eq_toInt brnV brdV bpxV bpyV bpzV baxV bayV bazV
        exact hQ0 fun h => hc ((bv64_eq_iff_toInt_eq _ _).mpr (by
          rw [hlhs, hrhs, bv32_sext64_ofInt_toInt hrn, bv32_sext64_ofInt_toInt hrd,
            bv64_ofInt_toInt hpx, bv64_ofInt_toInt hpy, bv64_ofInt_toInt hpz,
            bv64_ofInt_toInt hax, bv64_ofInt_toInt hay, bv64_ofInt_toInt haz]
          exact h.2.2.2.2.2.2.2.2.2.2.2.1))
    · ftactic =>
        rename_i _brn _brd _bax bay baz _bdx _bdy _bdz _bpx bpy bpz _bnx bny bnz
          _hd2 _hn2 _hud _hrad
        have ⟨bayV, _⟩ := mink_c64_ok hay bay
        have ⟨bazV, _⟩ := mink_c64_ok haz baz
        have ⟨bpyV, _⟩ := mink_c64_ok hpy bpy
        have ⟨bpzV, _⟩ := mink_c64_ok hpz bpz
        have ⟨bnyV, _⟩ := mink_c64_ok hny bny
        have ⟨bnzV, _⟩ := mink_c64_ok hnz bnz
        have hcx := bv64_diff_cross_comp_toInt bpyV bayV bpzV bazV bnyV bnzV
        exact hQ0 fun h => hc ((bv64_eq_iff_toInt_eq _ _).mpr (by
          rw [hcx, BitVec.toInt_zero, bv64_ofInt_toInt hpy, bv64_ofInt_toInt hay,
            bv64_ofInt_toInt hpz, bv64_ofInt_toInt haz, bv64_ofInt_toInt hny,
            bv64_ofInt_toInt hnz]
          exact congrArg Vec3Z.x h.2.2.2.2.2.2.2.2.2.2.2.2.1))
    · ftactic =>
        rename_i _brn _brd bax _bay baz _bdx _bdy _bdz bpx _bpy bpz bnx _bny bnz
          _hd2 _hn2 _hud _hrad _hcx
        have ⟨baxV, _⟩ := mink_c64_ok hax bax
        have ⟨bazV, _⟩ := mink_c64_ok haz baz
        have ⟨bpxV, _⟩ := mink_c64_ok hpx bpx
        have ⟨bpzV, _⟩ := mink_c64_ok hpz bpz
        have ⟨bnxV, _⟩ := mink_c64_ok hnx bnx
        have ⟨bnzV, _⟩ := mink_c64_ok hnz bnz
        have hcy := bv64_diff_cross_comp_toInt bpzV bazV bpxV baxV bnzV bnxV
        exact hQ0 fun h => hc ((bv64_eq_iff_toInt_eq _ _).mpr (by
          rw [hcy, BitVec.toInt_zero, bv64_ofInt_toInt hpz, bv64_ofInt_toInt haz,
            bv64_ofInt_toInt hpx, bv64_ofInt_toInt hax, bv64_ofInt_toInt hnz,
            bv64_ofInt_toInt hnx]
          exact congrArg Vec3Z.y h.2.2.2.2.2.2.2.2.2.2.2.2.1))
    · ftactic =>
        rename_i _brn _brd bax bay _baz _bdx _bdy _bdz bpx bpy _bpz bnx bny _bnz
          _hd2 _hn2 _hud _hrad _hcx _hcy
        have ⟨baxV, _⟩ := mink_c64_ok hax bax
        have ⟨bayV, _⟩ := mink_c64_ok hay bay
        have ⟨bpxV, _⟩ := mink_c64_ok hpx bpx
        have ⟨bpyV, _⟩ := mink_c64_ok hpy bpy
        have ⟨bnxV, _⟩ := mink_c64_ok hnx bnx
        have ⟨bnyV, _⟩ := mink_c64_ok hny bny
        have hcz := bv64_diff_cross_comp_toInt bpxV baxV bpyV bayV bnxV bnyV
        exact hQ0 fun h => hc ((bv64_eq_iff_toInt_eq _ _).mpr (by
          rw [hcz, BitVec.toInt_zero, bv64_ofInt_toInt hpx, bv64_ofInt_toInt hax,
            bv64_ofInt_toInt hpy, bv64_ofInt_toInt hay, bv64_ofInt_toInt hnx,
            bv64_ofInt_toInt hny]
          exact congrArg Vec3Z.z h.2.2.2.2.2.2.2.2.2.2.2.2.1))
    · ftactic =>
        rename_i _brn _brd bax bay baz _bdx _bdy _bdz bpx bpy bpz bnx bny bnz
          _hd2 _hn2 _hud _hrad _hcx _hcy _hcz
        have ⟨baxV, _⟩ := mink_c64_ok hax bax
        have ⟨bayV, _⟩ := mink_c64_ok hay bay
        have ⟨bazV, _⟩ := mink_c64_ok haz baz
        have ⟨bpxV, _⟩ := mink_c64_ok hpx bpx
        have ⟨bpyV, _⟩ := mink_c64_ok hpy bpy
        have ⟨bpzV, _⟩ := mink_c64_ok hpz bpz
        have ⟨bnxV, _⟩ := mink_c64_ok hnx bnx
        have ⟨bnyV, _⟩ := mink_c64_ok hny bny
        have ⟨bnzV, _⟩ := mink_c64_ok hnz bnz
        obtain ⟨_, _, _, hunEq⟩ :=
          bv64_diff_dot_toInt bpxV bpyV bpzV baxV bayV bazV bnxV bnyV bnzV
        have hle := (bv64_sle_zero_true_iff _).mp hc
        rw [hunEq, bv64_ofInt_toInt hpx, bv64_ofInt_toInt hpy, bv64_ofInt_toInt hpz,
          bv64_ofInt_toInt hax, bv64_ofInt_toInt hay, bv64_ofInt_toInt haz,
          bv64_ofInt_toInt hnx, bv64_ofInt_toInt hny, bv64_ofInt_toInt hnz] at hle
        exact hQ0 fun h => by
          have hpos := h.2.2.2.2.2.2.2.2.2.2.2.2.2
          simp only [vec3Dot, vec3Sub] at hpos; omega
    · ftactic =>
        rename_i brn brd bax bay baz bdx bdy bdz bpx bpy bpz bnx bny bnz
          hd2 hn2 hud hrad hcx hcy hcz
        have ⟨brnV, brnI⟩ := mink_r32_ok hrn brn
        have ⟨brdV, brdI⟩ := mink_r32_ok hrd brd
        have ⟨baxV, baxI⟩ := mink_c64_ok hax bax
        have ⟨bayV, bayI⟩ := mink_c64_ok hay bay
        have ⟨bazV, bazI⟩ := mink_c64_ok haz baz
        have ⟨bdxV, bdxI⟩ := mink_c64_ok hdx bdx
        have ⟨bdyV, bdyI⟩ := mink_c64_ok hdy bdy
        have ⟨bdzV, bdzI⟩ := mink_c64_ok hdz bdz
        have ⟨bpxV, bpxI⟩ := mink_c64_ok hpx bpx
        have ⟨bpyV, bpyI⟩ := mink_c64_ok hpy bpy
        have ⟨bpzV, bpzI⟩ := mink_c64_ok hpz bpz
        have ⟨bnxV, bnxI⟩ := mink_c64_ok hnx bnx
        have ⟨bnyV, bnyI⟩ := mink_c64_ok hny bny
        have ⟨bnzV, bnzI⟩ := mink_c64_ok hnz bnz
        obtain ⟨hd2Eq, _, _⟩ := bv64_vec3_normSq_coord_toInt bdxV bdyV bdzV
        obtain ⟨hn2Eq, _, _⟩ := bv64_vec3_normSq_coord_toInt bnxV bnyV bnzV
        obtain ⟨_, _, _, hudEq⟩ :=
          bv64_diff_dot_toInt bpxV bpyV bpzV baxV bayV bazV bdxV bdyV bdzV
        obtain ⟨hlhs, hrhs⟩ :=
          bv64_diff_rad_eq_toInt brnV brdV bpxV bpyV bpzV baxV bayV bazV
        have hcxE := bv64_diff_cross_comp_toInt bpyV bayV bpzV bazV bnyV bnzV
        have hcyE := bv64_diff_cross_comp_toInt bpzV bazV bpxV baxV bnzV bnxV
        have hczE := bv64_diff_cross_comp_toInt bpxV baxV bpyV bayV bnxV bnyV
        obtain ⟨_, _, _, hunEq⟩ :=
          bv64_diff_dot_toInt bpxV bpyV bpzV baxV bayV bazV bnxV bnyV bnzV
        have hd2P := (bv64_sle_zero_false_iff _).mp hd2
        rw [hd2Eq, bv64_ofInt_toInt hdx, bv64_ofInt_toInt hdy, bv64_ofInt_toInt hdz] at hd2P
        have hn2P := (bv64_sle_zero_false_iff _).mp hn2
        rw [hn2Eq, bv64_ofInt_toInt hnx, bv64_ofInt_toInt hny, bv64_ofInt_toInt hnz] at hn2P
        have hud0 := (bv64_eq_iff_toInt_eq _ _).mp hud
        rw [hudEq, BitVec.toInt_zero, bv64_ofInt_toInt hpx, bv64_ofInt_toInt hpy,
          bv64_ofInt_toInt hpz, bv64_ofInt_toInt hax, bv64_ofInt_toInt hay,
          bv64_ofInt_toInt haz, bv64_ofInt_toInt hdx, bv64_ofInt_toInt hdy,
          bv64_ofInt_toInt hdz] at hud0
        have hradI := (bv64_eq_iff_toInt_eq _ _).mp hrad
        rw [hlhs, hrhs, bv32_sext64_ofInt_toInt hrn, bv32_sext64_ofInt_toInt hrd,
          bv64_ofInt_toInt hpx, bv64_ofInt_toInt hpy, bv64_ofInt_toInt hpz,
          bv64_ofInt_toInt hax, bv64_ofInt_toInt hay, bv64_ofInt_toInt haz] at hradI
        have hcx0 := (bv64_eq_iff_toInt_eq _ _).mp hcx
        rw [hcxE, BitVec.toInt_zero, bv64_ofInt_toInt hpy, bv64_ofInt_toInt hay,
          bv64_ofInt_toInt hpz, bv64_ofInt_toInt haz, bv64_ofInt_toInt hny,
          bv64_ofInt_toInt hnz] at hcx0
        have hcy0 := (bv64_eq_iff_toInt_eq _ _).mp hcy
        rw [hcyE, BitVec.toInt_zero, bv64_ofInt_toInt hpz, bv64_ofInt_toInt haz,
          bv64_ofInt_toInt hpx, bv64_ofInt_toInt hax, bv64_ofInt_toInt hnz,
          bv64_ofInt_toInt hnx] at hcy0
        have hcz0 := (bv64_eq_iff_toInt_eq _ _).mp hcz
        rw [hczE, BitVec.toInt_zero, bv64_ofInt_toInt hpx, bv64_ofInt_toInt hax,
          bv64_ofInt_toInt hpy, bv64_ofInt_toInt hay, bv64_ofInt_toInt hnx,
          bv64_ofInt_toInt hny] at hcz0
        have hunP := (bv64_sle_zero_false_iff _).mp hc
        rw [hunEq, bv64_ofInt_toInt hpx, bv64_ofInt_toInt hpy, bv64_ofInt_toInt hpz,
          bv64_ofInt_toInt hax, bv64_ofInt_toInt hay, bv64_ofInt_toInt haz,
          bv64_ofInt_toInt hnx, bv64_ofInt_toInt hny, bv64_ofInt_toInt hnz] at hunP
        have hcross0 : vec3Cross (vec3Sub c.p c.a) c.n = vec3Zero := by
          unfold vec3Cross vec3Sub vec3Zero; dsimp only; rw [hcx0, hcy0, hcz0]
        exact hQ1 ⟨brnI, brdI, ⟨baxI, bayI, bazI⟩, ⟨bdxI, bdyI, bdzI⟩,
          ⟨bpxI, bpyI, bpzI⟩, ⟨bnxI, bnyI, bnzI⟩,
          by unfold inMinkPosRadius at brnI; omega,
          by unfold inMinkPosRadius at brdI; omega,
          hd2P, hn2P, hud0, hradI, hcross0, hunP⟩

#assert_std3 brep_mink_check_cyl_edge_wp

/-! ## 4. `brep_mink_check_sphere_corner_wp` (`3`) -/

public theorem brep_mink_check_sphere_corner_wp (Γ : Env) :
    ∀ xs m Q X, brepMinkCheckSphereCornerSpec xs m Q X →
      Func.wp Γ brep_mink_check_sphere_corner.body xs m Q X := by
  dsimp [brep_mink_check_sphere_corner]
  rintro ⟨cPtr, ⟨⟩⟩ m Q X ⟨c, hC, hQ⟩
  obtain ⟨_, hrn, hrd, _, _, hnx, hny, hnz, hax, hay, haz, _, _, _, hpx, hpy, hpz,
    _, lrn, lrd, _, _, lnx, lny, lnz, lax, lay, laz, _, _, _, lpx, lpy, lpz⟩ :=
    minkOffsetCertAt_loads hC
  have hQ0 : ¬ SphereCornerCertOk c → Q (0#64, ()) m := fun hneg =>
    hQ 0#64 (Or.inl rfl) ⟨fun h => absurd h (by decide), fun h => absurd h hneg⟩
  have hQ1 : SphereCornerCertOk c → Q (1#64, ()) m := fun hok =>
    hQ 1#64 (Or.inr rfl) ⟨fun _ => hok, fun _ => rfl⟩
  clear hQ
  unfold Func.wp brep_mink_check_sphere_corner_body
  apply wp_step_add_load32_sext lrn
  apply wp_step_add_load32_sext lrd
  apply wp_step_add_load64 lax
  apply wp_step_add_load64 lay
  apply wp_step_add_load64 laz
  apply wp_step_add_load64 lpx
  apply wp_step_add_load64 lpy
  apply wp_step_add_load64 lpz
  apply wp_step_add_load64 lnx
  apply wp_step_add_load64 lny
  apply wp_step_add_load64 lnz
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ0 fun h => mink_r32_fail hrn hc h.1
    · ftactic => exact hQ0 fun h => mink_r32_fail hrd hc h.2.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hax hc h.2.2.1.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hay hc h.2.2.1.2.1
    · ftactic => exact hQ0 fun h => mink_c64_fail haz hc h.2.2.1.2.2
    · ftactic => exact hQ0 fun h => mink_c64_fail hpx hc h.2.2.2.1.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hpy hc h.2.2.2.1.2.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hpz hc h.2.2.2.1.2.2
    · ftactic => exact hQ0 fun h => mink_c64_fail hnx hc h.2.2.2.2.1.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hny hc h.2.2.2.2.1.2.1
    · ftactic => exact hQ0 fun h => mink_c64_fail hnz hc h.2.2.2.2.1.2.2
    · ftactic =>
        rename_i _brn _brd _bax _bay _baz _bpx _bpy _bpz bnx bny bnz
        have ⟨bnxV, _⟩ := mink_c64_ok hnx bnx
        have ⟨bnyV, _⟩ := mink_c64_ok hny bny
        have ⟨bnzV, _⟩ := mink_c64_ok hnz bnz
        obtain ⟨hn2Eq, _, _⟩ := bv64_vec3_normSq_coord_toInt bnxV bnyV bnzV
        have hle := (bv64_sle_zero_true_iff _).mp hc
        rw [hn2Eq, bv64_ofInt_toInt hnx, bv64_ofInt_toInt hny, bv64_ofInt_toInt hnz] at hle
        exact hQ0 fun h => by
          have hpos := h.2.2.2.2.2.2.2.1; unfold vec3NormSq vec3Dot at hpos; omega
    · ftactic =>
        rename_i brn brd bax bay baz bpx bpy bpz _bnx _bny _bnz _hn2
        have ⟨brnV, _⟩ := mink_r32_ok hrn brn
        have ⟨brdV, _⟩ := mink_r32_ok hrd brd
        have ⟨baxV, _⟩ := mink_c64_ok hax bax
        have ⟨bayV, _⟩ := mink_c64_ok hay bay
        have ⟨bazV, _⟩ := mink_c64_ok haz baz
        have ⟨bpxV, _⟩ := mink_c64_ok hpx bpx
        have ⟨bpyV, _⟩ := mink_c64_ok hpy bpy
        have ⟨bpzV, _⟩ := mink_c64_ok hpz bpz
        obtain ⟨hlhs, hrhs⟩ :=
          bv64_diff_rad_eq_toInt brnV brdV bpxV bpyV bpzV baxV bayV bazV
        exact hQ0 fun h => hc ((bv64_eq_iff_toInt_eq _ _).mpr (by
          rw [hlhs, hrhs, bv32_sext64_ofInt_toInt hrn, bv32_sext64_ofInt_toInt hrd,
            bv64_ofInt_toInt hpx, bv64_ofInt_toInt hpy, bv64_ofInt_toInt hpz,
            bv64_ofInt_toInt hax, bv64_ofInt_toInt hay, bv64_ofInt_toInt haz]
          exact h.2.2.2.2.2.2.2.2.1))
    · ftactic =>
        rename_i _brn _brd _bax bay baz _bpx bpy bpz _bnx bny bnz _hn2 _hrad
        have ⟨bayV, _⟩ := mink_c64_ok hay bay
        have ⟨bazV, _⟩ := mink_c64_ok haz baz
        have ⟨bpyV, _⟩ := mink_c64_ok hpy bpy
        have ⟨bpzV, _⟩ := mink_c64_ok hpz bpz
        have ⟨bnyV, _⟩ := mink_c64_ok hny bny
        have ⟨bnzV, _⟩ := mink_c64_ok hnz bnz
        have hcx := bv64_diff_cross_comp_toInt bpyV bayV bpzV bazV bnyV bnzV
        exact hQ0 fun h => hc ((bv64_eq_iff_toInt_eq _ _).mpr (by
          rw [hcx, BitVec.toInt_zero, bv64_ofInt_toInt hpy, bv64_ofInt_toInt hay,
            bv64_ofInt_toInt hpz, bv64_ofInt_toInt haz, bv64_ofInt_toInt hny,
            bv64_ofInt_toInt hnz]
          exact congrArg Vec3Z.x h.2.2.2.2.2.2.2.2.2.1))
    · ftactic =>
        rename_i _brn _brd bax _bay baz bpx _bpy bpz bnx _bny bnz _hn2 _hrad _hcx
        have ⟨baxV, _⟩ := mink_c64_ok hax bax
        have ⟨bazV, _⟩ := mink_c64_ok haz baz
        have ⟨bpxV, _⟩ := mink_c64_ok hpx bpx
        have ⟨bpzV, _⟩ := mink_c64_ok hpz bpz
        have ⟨bnxV, _⟩ := mink_c64_ok hnx bnx
        have ⟨bnzV, _⟩ := mink_c64_ok hnz bnz
        have hcy := bv64_diff_cross_comp_toInt bpzV bazV bpxV baxV bnzV bnxV
        exact hQ0 fun h => hc ((bv64_eq_iff_toInt_eq _ _).mpr (by
          rw [hcy, BitVec.toInt_zero, bv64_ofInt_toInt hpz, bv64_ofInt_toInt haz,
            bv64_ofInt_toInt hpx, bv64_ofInt_toInt hax, bv64_ofInt_toInt hnz,
            bv64_ofInt_toInt hnx]
          exact congrArg Vec3Z.y h.2.2.2.2.2.2.2.2.2.1))
    · ftactic =>
        rename_i _brn _brd bax bay _baz bpx bpy _bpz bnx bny _bnz _hn2 _hrad _hcx _hcy
        have ⟨baxV, _⟩ := mink_c64_ok hax bax
        have ⟨bayV, _⟩ := mink_c64_ok hay bay
        have ⟨bpxV, _⟩ := mink_c64_ok hpx bpx
        have ⟨bpyV, _⟩ := mink_c64_ok hpy bpy
        have ⟨bnxV, _⟩ := mink_c64_ok hnx bnx
        have ⟨bnyV, _⟩ := mink_c64_ok hny bny
        have hcz := bv64_diff_cross_comp_toInt bpxV baxV bpyV bayV bnxV bnyV
        exact hQ0 fun h => hc ((bv64_eq_iff_toInt_eq _ _).mpr (by
          rw [hcz, BitVec.toInt_zero, bv64_ofInt_toInt hpx, bv64_ofInt_toInt hax,
            bv64_ofInt_toInt hpy, bv64_ofInt_toInt hay, bv64_ofInt_toInt hnx,
            bv64_ofInt_toInt hny]
          exact congrArg Vec3Z.z h.2.2.2.2.2.2.2.2.2.1))
    · ftactic =>
        rename_i _brn _brd bax bay baz bpx bpy bpz bnx bny bnz _hn2 _hrad _hcx _hcy _hcz
        have ⟨baxV, _⟩ := mink_c64_ok hax bax
        have ⟨bayV, _⟩ := mink_c64_ok hay bay
        have ⟨bazV, _⟩ := mink_c64_ok haz baz
        have ⟨bpxV, _⟩ := mink_c64_ok hpx bpx
        have ⟨bpyV, _⟩ := mink_c64_ok hpy bpy
        have ⟨bpzV, _⟩ := mink_c64_ok hpz bpz
        have ⟨bnxV, _⟩ := mink_c64_ok hnx bnx
        have ⟨bnyV, _⟩ := mink_c64_ok hny bny
        have ⟨bnzV, _⟩ := mink_c64_ok hnz bnz
        obtain ⟨_, _, _, hunEq⟩ :=
          bv64_diff_dot_toInt bpxV bpyV bpzV baxV bayV bazV bnxV bnyV bnzV
        have hle := (bv64_sle_zero_true_iff _).mp hc
        rw [hunEq, bv64_ofInt_toInt hpx, bv64_ofInt_toInt hpy, bv64_ofInt_toInt hpz,
          bv64_ofInt_toInt hax, bv64_ofInt_toInt hay, bv64_ofInt_toInt haz,
          bv64_ofInt_toInt hnx, bv64_ofInt_toInt hny, bv64_ofInt_toInt hnz] at hle
        exact hQ0 fun h => by
          have hpos := h.2.2.2.2.2.2.2.2.2.2
          simp only [vec3Dot, vec3Sub] at hpos; omega
    · ftactic =>
        rename_i brn brd bax bay baz bpx bpy bpz bnx bny bnz hn2 hrad hcx hcy hcz
        have ⟨brnV, brnI⟩ := mink_r32_ok hrn brn
        have ⟨brdV, brdI⟩ := mink_r32_ok hrd brd
        have ⟨baxV, baxI⟩ := mink_c64_ok hax bax
        have ⟨bayV, bayI⟩ := mink_c64_ok hay bay
        have ⟨bazV, bazI⟩ := mink_c64_ok haz baz
        have ⟨bpxV, bpxI⟩ := mink_c64_ok hpx bpx
        have ⟨bpyV, bpyI⟩ := mink_c64_ok hpy bpy
        have ⟨bpzV, bpzI⟩ := mink_c64_ok hpz bpz
        have ⟨bnxV, bnxI⟩ := mink_c64_ok hnx bnx
        have ⟨bnyV, bnyI⟩ := mink_c64_ok hny bny
        have ⟨bnzV, bnzI⟩ := mink_c64_ok hnz bnz
        obtain ⟨hn2Eq, _, _⟩ := bv64_vec3_normSq_coord_toInt bnxV bnyV bnzV
        obtain ⟨hlhs, hrhs⟩ :=
          bv64_diff_rad_eq_toInt brnV brdV bpxV bpyV bpzV baxV bayV bazV
        have hcxE := bv64_diff_cross_comp_toInt bpyV bayV bpzV bazV bnyV bnzV
        have hcyE := bv64_diff_cross_comp_toInt bpzV bazV bpxV baxV bnzV bnxV
        have hczE := bv64_diff_cross_comp_toInt bpxV baxV bpyV bayV bnxV bnyV
        obtain ⟨_, _, _, hunEq⟩ :=
          bv64_diff_dot_toInt bpxV bpyV bpzV baxV bayV bazV bnxV bnyV bnzV
        have hn2P := (bv64_sle_zero_false_iff _).mp hn2
        rw [hn2Eq, bv64_ofInt_toInt hnx, bv64_ofInt_toInt hny, bv64_ofInt_toInt hnz] at hn2P
        have hradI := (bv64_eq_iff_toInt_eq _ _).mp hrad
        rw [hlhs, hrhs, bv32_sext64_ofInt_toInt hrn, bv32_sext64_ofInt_toInt hrd,
          bv64_ofInt_toInt hpx, bv64_ofInt_toInt hpy, bv64_ofInt_toInt hpz,
          bv64_ofInt_toInt hax, bv64_ofInt_toInt hay, bv64_ofInt_toInt haz] at hradI
        have hcx0 := (bv64_eq_iff_toInt_eq _ _).mp hcx
        rw [hcxE, BitVec.toInt_zero, bv64_ofInt_toInt hpy, bv64_ofInt_toInt hay,
          bv64_ofInt_toInt hpz, bv64_ofInt_toInt haz, bv64_ofInt_toInt hny,
          bv64_ofInt_toInt hnz] at hcx0
        have hcy0 := (bv64_eq_iff_toInt_eq _ _).mp hcy
        rw [hcyE, BitVec.toInt_zero, bv64_ofInt_toInt hpz, bv64_ofInt_toInt haz,
          bv64_ofInt_toInt hpx, bv64_ofInt_toInt hax, bv64_ofInt_toInt hnz,
          bv64_ofInt_toInt hnx] at hcy0
        have hcz0 := (bv64_eq_iff_toInt_eq _ _).mp hcz
        rw [hczE, BitVec.toInt_zero, bv64_ofInt_toInt hpx, bv64_ofInt_toInt hax,
          bv64_ofInt_toInt hpy, bv64_ofInt_toInt hay, bv64_ofInt_toInt hnx,
          bv64_ofInt_toInt hny] at hcz0
        have hunP := (bv64_sle_zero_false_iff _).mp hc
        rw [hunEq, bv64_ofInt_toInt hpx, bv64_ofInt_toInt hpy, bv64_ofInt_toInt hpz,
          bv64_ofInt_toInt hax, bv64_ofInt_toInt hay, bv64_ofInt_toInt haz,
          bv64_ofInt_toInt hnx, bv64_ofInt_toInt hny, bv64_ofInt_toInt hnz] at hunP
        have hcross0 : vec3Cross (vec3Sub c.p c.a) c.n = vec3Zero := by
          unfold vec3Cross vec3Sub vec3Zero; dsimp only; rw [hcx0, hcy0, hcz0]
        exact hQ1 ⟨brnI, brdI, ⟨baxI, bayI, bazI⟩, ⟨bpxI, bpyI, bpzI⟩, ⟨bnxI, bnyI, bnzI⟩,
          by unfold inMinkPosRadius at brnI; omega,
          by unfold inMinkPosRadius at brdI; omega,
          hn2P, hradI, hcross0, hunP⟩

#assert_std3 brep_mink_check_sphere_corner_wp

/-! ## 5. `brep_check_minkowski_offset_wp` (`4`) -/

private theorem zext32_eq_const_iff_mc {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 64) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 c ↔ a = c := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_mc _ ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at h1
    exact h1
  · intro h; subst h; apply BitVec.eq_of_toNat_eq
    rw [bv32_zext64_toNat_mc _ ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

public theorem brep_check_minkowski_offset_wp (Γ : Env)
    (hPlane : Γ.Has "brep_mink_check_offset_plane" brepMinkCheckOffsetPlaneSpec)
    (hCyl : Γ.Has "brep_mink_check_cyl_edge" brepMinkCheckCylEdgeSpec)
    (hSph : Γ.Has "brep_mink_check_sphere_corner" brepMinkCheckSphereCornerSpec) :
    ∀ xs m Q X, brepCheckMinkowskiOffsetSpec xs m Q X →
      Func.wp Γ brep_check_minkowski_offset.body xs m Q X := by
  dsimp [brep_check_minkowski_offset]
  rintro ⟨certsPtr, nBv, ⟨⟩⟩ m Q X ⟨certs, rfl, ⟨hLen, hArr⟩, hQ⟩
  have hLen64 : (BitVec.ofNat 64 certs.length).toNat = certs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hQ0 : ¬ MinkOffsetArrayOk certs → Q (0#64, ()) m := fun hneg =>
    hQ 0#64 (Or.inl rfl) ⟨fun h => absurd h (by decide), fun h => absurd h hneg⟩
  have hQ1 : MinkOffsetArrayOk certs → Q (1#64, ()) m := fun hok =>
    hQ 1#64 (Or.inr rfl) ⟨fun _ => hok, fun _ => rfl⟩
  clear hQ
  unfold Func.wp brep_check_minkowski_offset_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : certs.length = 0 := by
          have := congrArg BitVec.toNat hc
          rw [hLen64] at this; exact this
        exact hQ0 fun h => by have := h.1; omega
    · ftactic =>
        have hPos : 0 < certs.length := by
          by_cases hz : certs.length = 0
          · exfalso; apply hc; rw [hz]; rfl
          · omega
        floop_inv
          (inv := fun (i, ()) ml =>
            ml = m ∧ i.toNat ≤ certs.length ∧
            ∀ (j : Nat), j < i.toNat → ∀ (hj : j < certs.length),
              MinkOffsetCertOk (certs[j]'hj))
          (μ := fun (i, ()) => certs.length - i.toNat)
        · fjump
          have h0 : (0 : BitVec 64).toNat = 0 := rfl
          exact ⟨rfl, by omega, fun j hj _ => by omega⟩
        · rename_i ih hiLe hPrev
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hiLt : i.toNat < certs.length := by
                  have hlt : i.toNat < (BitVec.ofNat 64 certs.length).toNat := by assumption
                  omega
                have hi1Nat : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hCi : MinkOffsetCertAt (certsPtr + i * (128 : BitVec 64))
                    (certs[i.toNat]'hiLt) m := by
                  rw [bv64_mul128_eq]; exact hArr i.toNat hiLt
                have hKindLt : (certs[i.toNat]'hiLt).kind < 2 ^ 32 := hCi.1
                have lKind : loadVal m i32 (certsPtr + i * (128 : BitVec 64)) =
                    some (BitVec.ofNat 32 (certs[i.toNat]'hiLt).kind) := hCi.2.2.2.2.2.2.1
                apply wp_load32_mc lKind
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hk0 : (certs[i.toNat]'hiLt).kind = 0 :=
                        (zext32_eq_const_iff_mc hKindLt (by decide)).mp hc
                      apply wp_call_of_spec; apply hPlane; dsimp only [vals, Arg.val]
                      refine ⟨certs[i.toNat]'hiLt, hCi, fun rc _ hIff => ?_⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact hQ0 fun hAll => by
                              rcases hAll.2 i.toNat hiLt with ⟨_, hp⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
                              · exact hc (hIff.mpr hp)
                              · omega
                              · omega
                        · ftactic =>
                            change certs.length - (i + 1#64).toNat < certs.length - i.toNat
                            omega
                        · ftactic =>
                            have hOkI : MinkOffsetCertOk (certs[i.toNat]'hiLt) :=
                              Or.inl ⟨hk0, hIff.mp hc⟩
                            refine ⟨rfl, by change (i + 1#64).toNat ≤ _; omega, fun j hj hjL => ?_⟩
                            change j < (i + 1#64).toNat at hj
                            by_cases hje : j = i.toNat
                            · subst hje; exact hOkI
                            · exact hPrev j (by omega) hjL
                  · ftactic =>
                      have hk1 : (certs[i.toNat]'hiLt).kind = 1 :=
                        (zext32_eq_const_iff_mc hKindLt (by decide)).mp hc
                      apply wp_call_of_spec; apply hCyl; dsimp only [vals, Arg.val]
                      refine ⟨certs[i.toNat]'hiLt, hCi, fun rc _ hIff => ?_⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact hQ0 fun hAll => by
                              rcases hAll.2 i.toNat hiLt with ⟨h0, _⟩ | ⟨_, hcOk⟩ | ⟨h2, _⟩
                              · omega
                              · exact hc (hIff.mpr hcOk)
                              · omega
                        · ftactic =>
                            change certs.length - (i + 1#64).toNat < certs.length - i.toNat
                            omega
                        · ftactic =>
                            have hOkI : MinkOffsetCertOk (certs[i.toNat]'hiLt) :=
                              Or.inr (Or.inl ⟨hk1, hIff.mp hc⟩)
                            refine ⟨rfl, by change (i + 1#64).toNat ≤ _; omega, fun j hj hjL => ?_⟩
                            change j < (i + 1#64).toNat at hj
                            by_cases hje : j = i.toNat
                            · subst hje; exact hOkI
                            · exact hPrev j (by omega) hjL
                  · ftactic =>
                      have hk2 : (certs[i.toNat]'hiLt).kind = 2 :=
                        (zext32_eq_const_iff_mc hKindLt (by decide)).mp hc
                      apply wp_call_of_spec; apply hSph; dsimp only [vals, Arg.val]
                      refine ⟨certs[i.toNat]'hiLt, hCi, fun rc _ hIff => ?_⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact hQ0 fun hAll => by
                              rcases hAll.2 i.toNat hiLt with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hsOk⟩
                              · omega
                              · omega
                              · exact hc (hIff.mpr hsOk)
                        · ftactic =>
                            change certs.length - (i + 1#64).toNat < certs.length - i.toNat
                            omega
                        · ftactic =>
                            have hOkI : MinkOffsetCertOk (certs[i.toNat]'hiLt) :=
                              Or.inr (Or.inr ⟨hk2, hIff.mp hc⟩)
                            refine ⟨rfl, by change (i + 1#64).toNat ≤ _; omega, fun j hj hjL => ?_⟩
                            change j < (i + 1#64).toNat at hj
                            by_cases hje : j = i.toNat
                            · subst hje; exact hOkI
                            · exact hPrev j (by omega) hjL
                  · ftactic =>
                      rename_i hne0 hne1
                      have h0 : (certs[i.toNat]'hiLt).kind ≠ 0 :=
                        fun h => hne0 ((zext32_eq_const_iff_mc hKindLt (by decide)).mpr h)
                      have h1 : (certs[i.toNat]'hiLt).kind ≠ 1 :=
                        fun h => hne1 ((zext32_eq_const_iff_mc hKindLt (by decide)).mpr h)
                      have h2 : (certs[i.toNat]'hiLt).kind ≠ 2 :=
                        fun h => hc ((zext32_eq_const_iff_mc hKindLt (by decide)).mpr h)
                      exact hQ0 fun hAll => by
                        rcases hAll.2 i.toNat hiLt with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ <;> omega
            · ftactic =>
                have hEnd : i.toNat = certs.length := by
                  have hge : ¬ i.toNat < (BitVec.ofNat 64 certs.length).toNat := by assumption
                  omega
                exact hQ1 ⟨hPos, fun j hj => hPrev j (by omega) hj⟩

#assert_std3 brep_check_minkowski_offset_wp

/-! ## 6. `brep_mink_check_bounds_monotone_wp` (`5`) -/

private theorem bv64_eq_const_iff_mc {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 c ↔ a = c := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at h1
    exact h1
  · intro h; subst h; rfl

private theorem bv64_aabb_add_toInt {a r : Int} (ha : inI64Range a) (hr : inI64Range r)
    (haB : inMinkAabbCoord (BitVec.ofInt 64 a).toInt)
    (hrB : inMinkAabbRadius (BitVec.ofInt 64 r).toInt) :
    (BitVec.ofInt 64 a + BitVec.ofInt 64 r).toInt = a + r := by
  simp only [inMinkAabbCoord, inMinkAabbRadius, minkAabbBound] at haB hrB
  rw [bv64_add_toInt (by omega) (by omega), bv64_ofInt_toInt ha, bv64_ofInt_toInt hr]

private theorem bv64_aabb_sub_toInt {a r : Int} (ha : inI64Range a) (hr : inI64Range r)
    (haB : inMinkAabbCoord (BitVec.ofInt 64 a).toInt)
    (hrB : inMinkAabbRadius (BitVec.ofInt 64 r).toInt) :
    (BitVec.ofInt 64 a - BitVec.ofInt 64 r).toInt = a - r := by
  simp only [inMinkAabbCoord, inMinkAabbRadius, minkAabbBound] at haB hrB
  rw [bv64_sub_toInt (by omega) (by omega), bv64_ofInt_toInt ha, bv64_ofInt_toInt hr]

public theorem brep_mink_check_bounds_monotone_wp (Γ : Env) :
    ∀ xs m Q X, brepMinkCheckBoundsMonotoneSpec xs m Q X →
      Func.wp Γ brep_mink_check_bounds_monotone.body xs m Q X := by
  dsimp [brep_mink_check_bounds_monotone]
  rintro ⟨bPtr, ⟨⟩⟩ m Q X ⟨b, hB, hQ⟩
  rcases hB with ⟨hrI64, hop64, hLoA, hHiA, hLoB, hHiB, lr, lop⟩
  have hQ0 : ¬ MinkBoundsCertOk b → Q (0#64, ()) m := fun hneg =>
    hQ 0#64 (Or.inl rfl) ⟨fun h => absurd h (by decide), fun h => absurd h hneg⟩
  have hQ1 : MinkBoundsCertOk b → Q (1#64, ()) m := fun hok =>
    hQ 1#64 (Or.inr rfl) ⟨fun _ => hok, fun _ => rfl⟩
  clear hQ
  unfold Func.wp brep_mink_check_bounds_monotone_body
  apply wp_step_add_load64 lop
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h3 : (3 : BitVec 64).toNat = 3 := rfl
        have hgt : 3 < b.op := by
          rw [Nat.mod_eq_of_lt hop64] at hc; omega
        exact hQ0 fun h => by have := h.1; omega
    · ftactic =>
        have h3 : (3 : BitVec 64).toNat = 3 := rfl
        have hopLe3 : b.op ≤ 3 := by
          rw [Nat.mod_eq_of_lt hop64] at hc; omega
        apply wp_step_add_load64 lr
        sym =>
          fsteps_nogrp
          · ftactic => exact hQ0 fun h => mink_aabb_r_fail hrI64 hc h.2.1
          · ftactic =>
              have ⟨hrBV, hrOk⟩ := mink_aabb_r_ok hrI64 hc
              have hrPos : 0 < b.r := by unfold inMinkAabbRadius at hrOk; omega
              floop_inv
                (inv := fun (k, ()) ml =>
                  ml = m ∧ k.toNat ≤ 3 ∧
                  ∀ (j : Nat), j < k.toNat →
                    inMinkAabbCoord (b.loA.axis j) ∧ inMinkAabbCoord (b.hiA.axis j) ∧
                    inMinkAabbCoord (b.loB.axis j) ∧ inMinkAabbCoord (b.hiB.axis j) ∧
                    MinkBoundsAxisGeom b.op (b.loA.axis j) (b.hiA.axis j)
                      (b.loB.axis j) (b.hiB.axis j) b.r)
                (μ := fun (k, ()) => 3 - k.toNat)
              · fjump
                have h0 : (0 : BitVec 64).toNat = 0 := rfl
                exact ⟨rfl, by omega, fun j hj => by omega⟩
              · rename_i ih hkLe hPrev
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hkLt : k.toNat < 3 := by
                        have hlt : k.toNat < (3#64 : BitVec 64).toNat := by assumption
                        exact hlt
                      have hk1Nat : (k + 1#64).toNat = k.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      obtain ⟨hla64, lla⟩ := vec3I64At_axis_load hLoA k hkLt
                      obtain ⟨hha64, lha⟩ := vec3I64At_axis_load hHiA k hkLt
                      obtain ⟨hlb64, llb⟩ := vec3I64At_axis_load hLoB k hkLt
                      obtain ⟨hhb64, lhb⟩ := vec3I64At_axis_load hHiB k hkLt
                      apply wp_load64_mc lla
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_load64_mc lha
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_load64_mc llb
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_load64_mc lhb
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact hQ0 fun h => mink_aabb_c_fail hla64 hc (h.2.2.1 k.toNat hkLt).1
                        · ftactic =>
                            exact hQ0 fun h => mink_aabb_c_fail hha64 hc (h.2.2.1 k.toNat hkLt).2.1
                        · ftactic =>
                            exact hQ0 fun h =>
                              mink_aabb_c_fail hlb64 hc (h.2.2.1 k.toNat hkLt).2.2.1
                        · ftactic =>
                            exact hQ0 fun h =>
                              mink_aabb_c_fail hhb64 hc (h.2.2.1 k.toNat hkLt).2.2.2
                        · ftactic =>
                            have hge := (bv64_sle_true_iff _ _).mp hc
                            rw [bv64_ofInt_toInt hha64, bv64_ofInt_toInt hla64] at hge
                            exact hQ0 fun h => by
                              have := (h.2.2.2.2 k.toNat hkLt).1; omega
                        · ftactic =>
                            have hge := (bv64_sle_true_iff _ _).mp hc
                            rw [bv64_ofInt_toInt hhb64, bv64_ofInt_toInt hlb64] at hge
                            exact hQ0 fun h => by
                              have := (h.2.2.2.2 k.toNat hkLt).2.1; omega
                        · ftactic =>
                            rename_i bla _bha _blb _bhb _hlaLt _hlbLt hop0
                            have hopEq : b.op = 0 :=
                              (bv64_eq_const_iff_mc hop64 (by decide)).mp hop0
                            have ⟨blaV, _⟩ := mink_aabb_c_ok hla64 bla
                            have hsub := bv64_aabb_sub_toInt hla64 hrI64 blaV hrBV
                            exact hQ0 fun h => hc ((bv64_eq_iff_toInt_eq _ _).mpr (by
                              rw [bv64_ofInt_toInt hlb64, hsub]
                              have hcOp := (h.2.2.2.2 k.toNat hkLt).2.2.2
                              rw [hopEq] at hcOp
                              rcases hcOp with ⟨_, h1, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;>
                                omega))
                        · ftactic =>
                            rename_i _bla bha _blb _bhb _hlaLt _hlbLt hop0 _hlbEq
                            have hopEq : b.op = 0 :=
                              (bv64_eq_const_iff_mc hop64 (by decide)).mp hop0
                            have ⟨bhaV, _⟩ := mink_aabb_c_ok hha64 bha
                            have hadd := bv64_aabb_add_toInt hha64 hrI64 bhaV hrBV
                            exact hQ0 fun h => hc ((bv64_eq_iff_toInt_eq _ _).mpr (by
                              rw [bv64_ofInt_toInt hhb64, hadd]
                              have hcOp := (h.2.2.2.2 k.toNat hkLt).2.2.2
                              rw [hopEq] at hcOp
                              rcases hcOp with ⟨_, _, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;>
                                omega))
                        · ftactic =>
                            change 3 - (k + 1#64).toNat < 3 - k.toNat; omega
                        · ftactic =>
                            rename_i bla bha blb bhb hlaLt hlbLt hop0 hlbEq
                            have hopEq : b.op = 0 :=
                              (bv64_eq_const_iff_mc hop64 (by decide)).mp hop0
                            have ⟨blaV, blaI⟩ := mink_aabb_c_ok hla64 bla
                            have ⟨bhaV, bhaI⟩ := mink_aabb_c_ok hha64 bha
                            have ⟨_, blbI⟩ := mink_aabb_c_ok hlb64 blb
                            have ⟨_, bhbI⟩ := mink_aabb_c_ok hhb64 bhb
                            have hla' := (bv64_sle_false_iff _ _).mp hlaLt
                            rw [bv64_ofInt_toInt hha64, bv64_ofInt_toInt hla64] at hla'
                            have hlb' := (bv64_sle_false_iff _ _).mp hlbLt
                            rw [bv64_ofInt_toInt hhb64, bv64_ofInt_toInt hlb64] at hlb'
                            have hsub := bv64_aabb_sub_toInt hla64 hrI64 blaV hrBV
                            have hadd := bv64_aabb_add_toInt hha64 hrI64 bhaV hrBV
                            have h1 := (bv64_eq_iff_toInt_eq _ _).mp hlbEq
                            rw [bv64_ofInt_toInt hlb64, hsub] at h1
                            have h2 := (bv64_eq_iff_toInt_eq _ _).mp hc
                            rw [bv64_ofInt_toInt hhb64, hadd] at h2
                            refine ⟨rfl, by change (k + 1#64).toNat ≤ 3; omega, fun j hj => ?_⟩
                            change j < (k + 1#64).toNat at hj
                            by_cases hje : j = k.toNat
                            · subst hje
                              exact ⟨blaI, bhaI, blbI, bhbI, hla', hlb', hrPos,
                                Or.inl ⟨hopEq, h1, h2⟩⟩
                            · exact hPrev j (by omega)
                        · ftactic =>
                            rename_i bla _bha _blb _bhb _hlaLt _hlbLt _hop0 hop1
                            have hopEq : b.op = 1 :=
                              (bv64_eq_const_iff_mc hop64 (by decide)).mp hop1
                            have ⟨blaV, _⟩ := mink_aabb_c_ok hla64 bla
                            have hadd := bv64_aabb_add_toInt hla64 hrI64 blaV hrBV
                            exact hQ0 fun h => hc ((bv64_eq_iff_toInt_eq _ _).mpr (by
                              rw [bv64_ofInt_toInt hlb64, hadd]
                              have hcOp := (h.2.2.2.2 k.toNat hkLt).2.2.2
                              rw [hopEq] at hcOp
                              rcases hcOp with ⟨h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;>
                                omega))
                        · ftactic =>
                            rename_i _bla bha _blb _bhb _hlaLt _hlbLt _hop0 hop1 _hlbEq
                            have hopEq : b.op = 1 :=
                              (bv64_eq_const_iff_mc hop64 (by decide)).mp hop1
                            have ⟨bhaV, _⟩ := mink_aabb_c_ok hha64 bha
                            have hsub := bv64_aabb_sub_toInt hha64 hrI64 bhaV hrBV
                            exact hQ0 fun h => hc ((bv64_eq_iff_toInt_eq _ _).mpr (by
                              rw [bv64_ofInt_toInt hhb64, hsub]
                              have hcOp := (h.2.2.2.2 k.toNat hkLt).2.2.2
                              rw [hopEq] at hcOp
                              rcases hcOp with ⟨h1, _, _⟩ | ⟨_, _, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;>
                                omega))
                        · ftactic =>
                            change 3 - (k + 1#64).toNat < 3 - k.toNat; omega
                        · ftactic =>
                            rename_i bla bha blb bhb hlaLt hlbLt _hop0 hop1 hlbEq
                            have hopEq : b.op = 1 :=
                              (bv64_eq_const_iff_mc hop64 (by decide)).mp hop1
                            have ⟨blaV, blaI⟩ := mink_aabb_c_ok hla64 bla
                            have ⟨bhaV, bhaI⟩ := mink_aabb_c_ok hha64 bha
                            have ⟨_, blbI⟩ := mink_aabb_c_ok hlb64 blb
                            have ⟨_, bhbI⟩ := mink_aabb_c_ok hhb64 bhb
                            have hla' := (bv64_sle_false_iff _ _).mp hlaLt
                            rw [bv64_ofInt_toInt hha64, bv64_ofInt_toInt hla64] at hla'
                            have hlb' := (bv64_sle_false_iff _ _).mp hlbLt
                            rw [bv64_ofInt_toInt hhb64, bv64_ofInt_toInt hlb64] at hlb'
                            have hadd := bv64_aabb_add_toInt hla64 hrI64 blaV hrBV
                            have hsub := bv64_aabb_sub_toInt hha64 hrI64 bhaV hrBV
                            have h1 := (bv64_eq_iff_toInt_eq _ _).mp hlbEq
                            rw [bv64_ofInt_toInt hlb64, hadd] at h1
                            have h2 := (bv64_eq_iff_toInt_eq _ _).mp hc
                            rw [bv64_ofInt_toInt hhb64, hsub] at h2
                            refine ⟨rfl, by change (k + 1#64).toNat ≤ 3; omega, fun j hj => ?_⟩
                            change j < (k + 1#64).toNat at hj
                            by_cases hje : j = k.toNat
                            · subst hje
                              exact ⟨blaI, bhaI, blbI, bhbI, hla', hlb', hrPos,
                                Or.inr (Or.inl ⟨hopEq, h1, h2⟩)⟩
                            · exact hPrev j (by omega)
                        · ftactic =>
                            rename_i _bla _bha _blb _bhb _hlaLt _hlbLt _hop0 _hop1 hop2
                            have hopEq : b.op = 2 :=
                              (bv64_eq_const_iff_mc hop64 (by decide)).mp hop2
                            exact hQ0 fun h => hc ((bv64_eq_iff_toInt_eq _ _).mpr (by
                              rw [bv64_ofInt_toInt hlb64, bv64_ofInt_toInt hla64]
                              have hcOp := (h.2.2.2.2 k.toNat hkLt).2.2.2
                              rw [hopEq] at hcOp
                              rcases hcOp with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _, _⟩ <;>
                                omega))
                        · ftactic =>
                            rename_i _bla _bha _blb _bhb _hlaLt _hlbLt _hop0 _hop1 hop2 _hlbEq
                            have hopEq : b.op = 2 :=
                              (bv64_eq_const_iff_mc hop64 (by decide)).mp hop2
                            exact hQ0 fun h => hc ((bv64_eq_iff_toInt_eq _ _).mpr (by
                              rw [bv64_ofInt_toInt hhb64, bv64_ofInt_toInt hha64]
                              have hcOp := (h.2.2.2.2 k.toNat hkLt).2.2.2
                              rw [hopEq] at hcOp
                              rcases hcOp with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h2⟩ | ⟨h1, _, _⟩ <;>
                                omega))
                        · ftactic =>
                            change 3 - (k + 1#64).toNat < 3 - k.toNat; omega
                        · ftactic =>
                            rename_i bla bha blb bhb hlaLt hlbLt _hop0 _hop1 hop2 hlbEq
                            have hopEq : b.op = 2 :=
                              (bv64_eq_const_iff_mc hop64 (by decide)).mp hop2
                            have ⟨_, blaI⟩ := mink_aabb_c_ok hla64 bla
                            have ⟨_, bhaI⟩ := mink_aabb_c_ok hha64 bha
                            have ⟨_, blbI⟩ := mink_aabb_c_ok hlb64 blb
                            have ⟨_, bhbI⟩ := mink_aabb_c_ok hhb64 bhb
                            have hla' := (bv64_sle_false_iff _ _).mp hlaLt
                            rw [bv64_ofInt_toInt hha64, bv64_ofInt_toInt hla64] at hla'
                            have hlb' := (bv64_sle_false_iff _ _).mp hlbLt
                            rw [bv64_ofInt_toInt hhb64, bv64_ofInt_toInt hlb64] at hlb'
                            have h1 := (bv64_eq_iff_toInt_eq _ _).mp hlbEq
                            rw [bv64_ofInt_toInt hlb64, bv64_ofInt_toInt hla64] at h1
                            have h2 := (bv64_eq_iff_toInt_eq _ _).mp hc
                            rw [bv64_ofInt_toInt hhb64, bv64_ofInt_toInt hha64] at h2
                            refine ⟨rfl, by change (k + 1#64).toNat ≤ 3; omega, fun j hj => ?_⟩
                            change j < (k + 1#64).toNat at hj
                            by_cases hje : j = k.toNat
                            · subst hje
                              exact ⟨blaI, bhaI, blbI, bhbI, hla', hlb', hrPos,
                                Or.inr (Or.inr (Or.inl ⟨hopEq, h1, h2⟩))⟩
                            · exact hPrev j (by omega)
                        · ftactic =>
                            rename_i bla _bha _blb _bhb _hlaLt _hlbLt hne0 hne1 hne2
                            have h0 : b.op ≠ 0 :=
                              fun h => hne0 ((bv64_eq_const_iff_mc hop64 (by decide)).mpr h)
                            have h1 : b.op ≠ 1 :=
                              fun h => hne1 ((bv64_eq_const_iff_mc hop64 (by decide)).mpr h)
                            have h2 : b.op ≠ 2 :=
                              fun h => hne2 ((bv64_eq_const_iff_mc hop64 (by decide)).mpr h)
                            have hopEq : b.op = 3 := by omega
                            have ⟨blaV, _⟩ := mink_aabb_c_ok hla64 bla
                            have hadd := bv64_aabb_add_toInt hla64 hrI64 blaV hrBV
                            have hgt := (bv64_slt_true_iff _ _).mp hc
                            rw [bv64_ofInt_toInt hlb64, hadd] at hgt
                            exact hQ0 fun h => by
                              have hcOp := (h.2.2.2.2 k.toNat hkLt).2.2.2
                              rw [hopEq] at hcOp
                              rcases hcOp with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hle1, _⟩ <;>
                                omega
                        · ftactic =>
                            rename_i _bla _bha _blb bhb _hlaLt _hlbLt hne0 hne1 hne2 _hle1
                            have h0 : b.op ≠ 0 :=
                              fun h => hne0 ((bv64_eq_const_iff_mc hop64 (by decide)).mpr h)
                            have h1 : b.op ≠ 1 :=
                              fun h => hne1 ((bv64_eq_const_iff_mc hop64 (by decide)).mpr h)
                            have h2 : b.op ≠ 2 :=
                              fun h => hne2 ((bv64_eq_const_iff_mc hop64 (by decide)).mpr h)
                            have hopEq : b.op = 3 := by omega
                            have ⟨bhbV, _⟩ := mink_aabb_c_ok hhb64 bhb
                            have hadd := bv64_aabb_add_toInt hhb64 hrI64 bhbV hrBV
                            have hgt := (bv64_slt_true_iff _ _).mp hc
                            rw [bv64_ofInt_toInt hha64, hadd] at hgt
                            exact hQ0 fun h => by
                              have hcOp := (h.2.2.2.2 k.toNat hkLt).2.2.2
                              rw [hopEq] at hcOp
                              rcases hcOp with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hle2⟩ <;>
                                omega
                        · ftactic =>
                            change 3 - (k + 1#64).toNat < 3 - k.toNat; omega
                        · ftactic =>
                            rename_i bla bha blb bhb hlaLt hlbLt hne0 hne1 hne2 hle1
                            have h0 : b.op ≠ 0 :=
                              fun h => hne0 ((bv64_eq_const_iff_mc hop64 (by decide)).mpr h)
                            have h1 : b.op ≠ 1 :=
                              fun h => hne1 ((bv64_eq_const_iff_mc hop64 (by decide)).mpr h)
                            have h2 : b.op ≠ 2 :=
                              fun h => hne2 ((bv64_eq_const_iff_mc hop64 (by decide)).mpr h)
                            have hopEq : b.op = 3 := by omega
                            have ⟨blaV, blaI⟩ := mink_aabb_c_ok hla64 bla
                            have ⟨_, bhaI⟩ := mink_aabb_c_ok hha64 bha
                            have ⟨_, blbI⟩ := mink_aabb_c_ok hlb64 blb
                            have ⟨bhbV, bhbI⟩ := mink_aabb_c_ok hhb64 bhb
                            have hla' := (bv64_sle_false_iff _ _).mp hlaLt
                            rw [bv64_ofInt_toInt hha64, bv64_ofInt_toInt hla64] at hla'
                            have hlb' := (bv64_sle_false_iff _ _).mp hlbLt
                            rw [bv64_ofInt_toInt hhb64, bv64_ofInt_toInt hlb64] at hlb'
                            have hadd1 := bv64_aabb_add_toInt hla64 hrI64 blaV hrBV
                            have hadd2 := bv64_aabb_add_toInt hhb64 hrI64 bhbV hrBV
                            have h1' := (bv64_slt_false_iff _ _).mp hle1
                            rw [bv64_ofInt_toInt hlb64, hadd1] at h1'
                            have h2' := (bv64_slt_false_iff _ _).mp hc
                            rw [bv64_ofInt_toInt hha64, hadd2] at h2'
                            refine ⟨rfl, by change (k + 1#64).toNat ≤ 3; omega, fun j hj => ?_⟩
                            change j < (k + 1#64).toNat at hj
                            by_cases hje : j = k.toNat
                            · subst hje
                              exact ⟨blaI, bhaI, blbI, bhbI, hla', hlb', hrPos,
                                Or.inr (Or.inr (Or.inr ⟨hopEq, h1', h2'⟩))⟩
                            · exact hPrev j (by omega)
                  · ftactic =>
                      have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
                      have hEnd : k.toNat = 3 := by
                        have hge : ¬ k.toNat < (3#64 : BitVec 64).toNat := by assumption
                        omega
                      exact hQ1 ⟨hopLe3, hrOk,
                        fun j hj => by
                          obtain ⟨a1, a2, a3, a4, _⟩ := hPrev j (by omega)
                          exact ⟨a1, a2, a3, a4⟩,
                        hopLe3,
                        fun j hj => (hPrev j (by omega)).2.2.2.2⟩

#assert_std3 brep_mink_check_bounds_monotone_wp

/-! ## 7. Closed `SegCert`, `ModuleOk`, & `QbeUnit` (`brepMinkowskiCertUnit`) -/

@[expose] public def brepMinkowskiCertEnv : Env :=
  Env.ofTable brepMinkowskiCertSpecs

public theorem brepMinkowskiCertSegCert :
    SegCert [] brepMinkowskiCert_fns brepMinkowskiCertSpecs := by
  intro Γ _ hOwn
  have hPlane : Γ.Has "brep_mink_check_offset_plane" brepMinkCheckOffsetPlaneSpec :=
    hOwn.has
      (e := ⟨"brep_mink_check_offset_plane", [i64], [i64], brepMinkCheckOffsetPlaneSpec, false⟩)
      (by simp [brepMinkowskiCertSpecs]) (by xfree)
  have hCyl : Γ.Has "brep_mink_check_cyl_edge" brepMinkCheckCylEdgeSpec :=
    hOwn.has
      (e := ⟨"brep_mink_check_cyl_edge", [i64], [i64], brepMinkCheckCylEdgeSpec, false⟩)
      (by simp [brepMinkowskiCertSpecs]) (by xfree)
  have hSph : Γ.Has "brep_mink_check_sphere_corner" brepMinkCheckSphereCornerSpec :=
    hOwn.has
      (e := ⟨"brep_mink_check_sphere_corner", [i64], [i64], brepMinkCheckSphereCornerSpec, false⟩)
      (by simp [brepMinkowskiCertSpecs]) (by xfree)
  simp only [TableImpl, brepMinkowskiCert_fns, brepMinkowskiCertSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_mink_check_offset_plane_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_mink_check_cyl_edge_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_mink_check_sphere_corner_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_check_minkowski_offset_wp Γ hPlane hCyl hSph⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_mink_check_bounds_monotone_wp Γ⟩,
    trivial⟩

public theorem brepMinkowskiCertMod_checkAcyclic :
    brepMinkowskiCertMod.checkAcyclic = true := by
  decide +kernel

public theorem brepMinkowskiCert_allFns_wf :
    AllFns Fn.Wf brepMinkowskiCertMod.fns := by
  simp only [AllFns, brepMinkowskiCertMod, brepMinkowskiCert_fns]
  exact ⟨brep_mink_check_offset_plane_wf, brep_mink_check_cyl_edge_wf,
    brep_mink_check_sphere_corner_wf, brep_check_minkowski_offset_wf,
    brep_mink_check_bounds_monotone_wf, trivial⟩

public theorem brepMinkowskiCertSpecs_sigs :
    brepMinkowskiCertSpecs.map SpecEntry.sig = brepMinkowskiCertMod.fns.map Fn.sig := by
  rfl

public theorem brepMinkowskiCertMod_ok :
    ModuleOk brepMinkowskiCertEnv brepMinkowskiCertMod :=
  ModuleOk.ofCanonicalSigs brepMinkowskiCertMod_checkAcyclic brepMinkowskiCert_allFns_wf
    brepMinkowskiCertSpecs_sigs fun Γ hSat => brepMinkowskiCertSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepMinkowskiCertUnit : QbeUnit :=
  ⟨brepMinkowskiCertMod, brepMinkowskiCertEnv, brepMinkowskiCertMod_ok⟩

#assert_std3 brepMinkowskiCertSegCert
#assert_std3 brepMinkowskiCertMod_checkAcyclic
#assert_std3 brepMinkowskiCert_allFns_wf
#assert_std3 brepMinkowskiCertSpecs_sigs
#assert_std3 brepMinkowskiCertMod_ok
#assert_std3 brepMinkowskiCertUnit

end LeanQbe.T.Examples.BRep.Proofs
