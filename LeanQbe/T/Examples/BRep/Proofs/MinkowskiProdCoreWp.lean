/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.MinkowskiProd
public import LeanQbe.T.Examples.BRep.Spec.MinkowskiProd
public import LeanQbe.T.Examples.BRep.Proofs.MinkowskiProdMath
import LeanQbe.T.Examples.BRep.Proofs.Bsp3DMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10 Core WP Proofs (`1`–`7`) for Phase 6 Wave P6-4 Minkowski & Chamfer Producer
  (`BRep/Proofs/MinkowskiProdCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for functions `1`–`7` + helper `7a`
of `BRep/Src/MinkowskiProd.lean`:
1. `brep_minkp_support_norm_wp`
2. `brep_minkp_offset_plane_linf_wp`
3. `brep_minkp_check_offset_planes_wp`
4. `brep_minkp_check_hspace_bounds_wp`
5. `brep_minkp_build_hspace_bsp_wp`
6. `brep_minkp_produce_erode_bsp_wp`
7a. `brep_minkp_write_axis_slab_wp`
7. `brep_minkp_produce_dilate_box_bsp_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.MinkowskiProd
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Reusable Load/Store, BitVec, & Separation-Logic Heap Helpers -/

public theorem wp_load64_mp {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem wp_store64_mp {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem bv64_ofNat_toNat_mp {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_add1_toNat_mp {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem bv64_mul64_mp (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (64 : BitVec 64).toNat = 64 from rfl, BitVec.toNat_ofNat,
      Nat.mul_comm]

public theorem bv64_mul32_mp (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
      Nat.mul_comm]

public theorem bv64_ofInt_toInt_mp {v : Int} (hv : minkpInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

public theorem bv64_toInt_inRange_mp (x : BitVec 64) : minkpInI64Range x.toInt :=
  ⟨x.le_toInt, x.toInt_lt⟩

public theorem bv64_ofInt_eq_iff_mp {a b : Int}
    (ha : minkpInI64Range a) (hb : minkpInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b :=
  ⟨fun h => by have hi := congrArg BitVec.toInt h
               rwa [bv64_ofInt_toInt_mp ha, bv64_ofInt_toInt_mp hb] at hi,
   fun h => by subst h; rfl⟩

public theorem bv64_ofInt_eq_zero_iff_mp {v : Int} (hv : minkpInI64Range v) :
    BitVec.ofInt 64 v = 0#64 ↔ v = 0 :=
  bv64_ofInt_eq_iff_mp hv (b := 0) ⟨by decide, by decide⟩

public theorem bv64_ofInt_slt_true_iff_mp {a b : Int}
    (ha : minkpInI64Range a) (hb : minkpInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, bv64_ofInt_toInt_mp ha, bv64_ofInt_toInt_mp hb]

public theorem bv64_sle_true_iff_mp {a b : BitVec 64} :
    a.sle b = true ↔ a.toInt ≤ b.toInt := BitVec.sle_iff_toInt_le

public theorem bv64_sle_false_iff_mp {a b : BitVec 64} :
    a.sle b = false ↔ b.toInt < a.toInt := by
  rw [← Bool.not_eq_true, BitVec.sle_iff_toInt_le, Int.not_le]

public theorem bv64_sle0_mp {x : BitVec 64} (h : x.sle (0 : BitVec 64) = true) :
    x.toInt ≤ 0 := bv64_sle_true_iff_mp.mp h
public theorem bv64_sgt0_mp {x : BitVec 64} (h : x.sle (0 : BitVec 64) = false) :
    0 < x.toInt := bv64_sle_false_iff_mp.mp h

public theorem bv64_slt_true_iff_mp {a b : BitVec 64} :
    a.slt b = true ↔ a.toInt < b.toInt := BitVec.slt_iff_toInt_lt

public theorem bv64_slt_false_iff_mp {a b : BitVec 64} :
    a.slt b = false ↔ b.toInt ≤ a.toInt := by
  rw [← Bool.not_eq_true, BitVec.slt_iff_toInt_lt, Int.not_lt]

public theorem bv64_ofInt_slt_false_iff_mp {a b : Int}
    (ha : minkpInI64Range a) (hb : minkpInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false ↔ b ≤ a := by
  rw [bv64_slt_false_iff_mp, bv64_ofInt_toInt_mp ha, bv64_ofInt_toInt_mp hb]

public theorem bv64_ofInt_mul_mp (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem bv64_ofInt_add_mp (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) (x := a) (y := b)).symm

public theorem bv64_ofInt_sub_mp (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

public theorem bv64_zero_sub_ofInt_mp (a : Int) :
    (0 : BitVec 64) - BitVec.ofInt 64 a = BitVec.ofInt 64 (-a) := by
  have h0 : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  rw [h0, bv64_ofInt_sub_mp, Int.zero_sub]

private theorem bv64_shift_le_iff_mp {v : Int} (hv : minkpInI64Range v)
    {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have htoInt : (BitVec.ofInt 64 v).toInt = v := bv64_ofInt_toInt_mp hv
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
    exact ⟨fun h => ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg B))
        (Int.natCast_nonneg _), Int.ofNat_le.mpr h⟩,
      fun h => Int.ofNat_le.mp h.2⟩
  case isFalse h2 =>
    subst htoInt
    have hn63 : 2 ^ 63 ≤ n :=
      Nat.le_of_mul_le_mul_left (c := 2)
        (by rw [show 2 * 2 ^ 63 = 2 ^ 64 from rfl]; exact Nat.le_of_not_lt h2) (by decide)
    let M : Int := ((2 ^ 64 : Nat) : Int)
    by_cases hwrap : n + B < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hwrap]
      have hgt : 2 * B < n + B :=
        Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hB (by decide))
            (by decide : 2 * 2 ^ 60 ≤ 2 ^ 63))
          (Nat.le_trans hn63 (Nat.le_add_right _ _))
      refine ⟨fun hle => absurd hgt (Nat.not_lt.mpr hle), fun ⟨hlo, _⟩ => ?_⟩
      have h1 := Int.add_le_add_right (Int.add_le_add_right hlo M) (B : Int)
      rw [Int.sub_add_cancel, Int.add_comm (-(B : Int)), Int.add_assoc, Int.add_left_neg,
          Int.add_zero, ← Int.natCast_add] at h1
      exact absurd hwrap (Nat.not_lt.mpr (Int.ofNat_le.mp h1))
    · have hwle : 2 ^ 64 ≤ n + B := Nat.le_of_not_lt hwrap
      have hsubLt : n + B - 2 ^ 64 < B :=
        Nat.sub_lt_left_of_lt_add hwle (Nat.add_lt_add_right hlt64 B)
      rw [Nat.mod_eq_sub_mod hwle,
          Nat.mod_eq_of_lt (Nat.lt_trans hsubLt (Nat.lt_trans hB (by decide)))]
      have hle2B : n + B - 2 ^ 64 ≤ 2 * B :=
        Nat.le_of_lt (Nat.lt_of_lt_of_le hsubLt (by rw [Nat.two_mul]; exact Nat.le_add_left B B))
      have hlo : -(B : Int) ≤ (n : Int) - M := by
        have h1 : M ≤ (n : Int) + (B : Int) := by
          rw [← Int.natCast_add]; exact Int.ofNat_le.mpr hwle
        have h2' := Int.sub_le_sub_right (Int.sub_le_sub_right h1 (B : Int)) M
        rw [Int.add_sub_cancel] at h2'
        have h3 : M - (B : Int) - M = -(B : Int) := by
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc,
              Int.add_comm (-(B : Int)), ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
        rwa [h3] at h2'
      have hhi : (n : Int) - M ≤ (B : Int) := by
        have h1 : (n : Int) ≤ M := Int.ofNat_le.mpr (Nat.le_of_lt hlt64)
        have h2' := Int.sub_le_sub_right h1 M
        rw [Int.sub_self] at h2'
        exact Int.le_trans h2' (Int.natCast_nonneg B)
      exact ⟨fun _ => ⟨hlo, hhi⟩, fun _ => hle2B⟩

public theorem bv64_coord_ok_mp {v : Int} (hv : minkpInI64Range v)
    (h : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    -bsp3dCoordBound ≤ v ∧ v ≤ bsp3dCoordBound :=
  (bv64_shift_le_iff_mp hv (B := 262144) (by decide)).mp (Nat.le_of_not_lt h)

public theorem bv64_coord_fail_mp {v : Int} (hv : minkpInI64Range v)
    (h : BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    ¬ (-bsp3dCoordBound ≤ v ∧ v ≤ bsp3dCoordBound) :=
  fun hb => Nat.not_lt.mpr ((bv64_shift_le_iff_mp hv (B := 262144) (by decide)).mpr hb) h

public theorem bv64_planeD_ok_mp {v : Int} (hv : minkpInI64Range v)
    (h : ¬ BitVec.toNat (549755813888 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (274877906944 : BitVec 64)) % 2 ^ 64) :
    -bsp3dPlaneDBound ≤ v ∧ v ≤ bsp3dPlaneDBound :=
  (bv64_shift_le_iff_mp hv (B := 274877906944) (by decide)).mp (Nat.le_of_not_lt h)

public theorem bv64_planeD_fail_mp {v : Int} (hv : minkpInI64Range v)
    (h : BitVec.toNat (549755813888 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (274877906944 : BitVec 64)) % 2 ^ 64) :
    ¬ (-bsp3dPlaneDBound ≤ v ∧ v ≤ bsp3dPlaneDBound) :=
  fun hb => Nat.not_lt.mpr ((bv64_shift_le_iff_mp hv (B := 274877906944) (by decide)).mpr hb) h

private theorem bv64_or_eq_zero_iff_mp (x y : BitVec 64) :
    (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 :=
  ⟨fun h => ⟨BitVec.eq_of_getElem_eq fun k hk => by
      have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢; exact h1.1,
    BitVec.eq_of_getElem_eq fun k hk => by
      have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢; exact h1.2⟩,
   fun ⟨hx, hy⟩ => by rw [hx, hy]; rfl⟩

public theorem bv64_or3_eq_zero_iff_mp (x y z : BitVec 64) :
    ((x ||| y) ||| z) = 0#64 ↔ x = 0#64 ∧ y = 0#64 ∧ z = 0#64 := by
  rw [bv64_or_eq_zero_iff_mp, bv64_or_eq_zero_iff_mp, and_assoc]

public theorem bv64_open_mask_bit_mp (omBv i : BitVec 64) (hi : i.toNat < 64) :
    ((omBv >>> (i.toNat % 64)) &&& (1 : BitVec 64)) =
      if minkpIsOpenFace omBv.toNat i.toNat then (1 : BitVec 64) else (0 : BitVec 64) := by
  rw [Nat.mod_eq_of_lt hi]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
      Nat.and_one_is_mod]
  unfold minkpIsOpenFace
  simp only [hi, decide_true, Bool.true_and, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (omBv.toNat >>> i.toNat) with h | h <;> simp [h]

public theorem fail6_iff_mp {P : Prop} (hNot : ¬ P) : (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩
public theorem fail5_iff_mp {P : Prop} (hNot : ¬ P) : (5#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

public theorem array64_four_eq_mp (p w0 w1 w2 w3 : BitVec 64) :
    array64 p [w0, w1, w2, w3] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) := by
  simp only [array64, sep_emp]; sep_perm!

public theorem array64_eight_eq_mp (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
       cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) := by
  simp only [array64, sep_emp]; sep_perm!

public theorem minkpPlaneRoArr_at_bv {p : BitVec 64} {planes : List Plane3D} {m : Mem 64}
    (hArr : MinkPlaneRoArrayAt p planes m) (k : BitVec 64) (hk : k.toNat < planes.length) :
    MinkPlaneRoAt (p + k * (32 : BitVec 64)) (planes[k.toNat]'hk) m := by
  rw [bv64_mul32_mp]; exact hArr.2 k.toNat hk

public theorem minkpVertRoArr_at_bv {p : BitVec 64} {verts : List Bsp3DVertModel} {m : Mem 64}
    (hArr : MinkpVertRoArrayAt p verts m) (k : BitVec 64) (hk : k.toNat < verts.length) :
    MinkpVertRoAt (p + k * (32 : BitVec 64)) (verts[k.toNat]'hk) m := by
  rw [bv64_mul32_mp]; exact hArr.2 k.toNat hk

public theorem minkpPlaneRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {ptr : BitVec 64} {pl : Plane3D}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → MinkPlaneRoAt ptr pl mR) :
    MinkPlaneRoAt ptr pl m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hRo := hR mR hRm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hRo with ⟨ha, hb, hc, hd, la, lb, lc, ld⟩
  exact ⟨ha, hb, hc, hd, loadVal_frame hEq la, loadVal_frame hEq lb,
    loadVal_frame hEq lc, loadVal_frame hEq ld⟩

public theorem minkpPlaneRoArrayAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {base : BitVec 64} {planes : List Plane3D}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → MinkPlaneRoArrayAt base planes mR) :
    MinkPlaneRoArrayAt base planes m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hRo := hR mR hRm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  refine ⟨hRo.1, fun i hi => ?_⟩
  rcases hRo.2 i hi with ⟨ha, hb, hc, hd, la, lb, lc, ld⟩
  exact ⟨ha, hb, hc, hd, loadVal_frame hEq la, loadVal_frame hEq lb,
    loadVal_frame hEq lc, loadVal_frame hEq ld⟩

public theorem minkpBoxRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {ptr : BitVec 64} {b : MinkBoxModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → MinkBoxRoAt ptr b mR) :
    MinkBoxRoAt ptr b m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hRo := hR mR hRm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hRo with ⟨h0, h1, h2, h3, h4, h5, l0, l1, l2, l3, l4, l5⟩
  exact ⟨h0, h1, h2, h3, h4, h5, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5⟩

public theorem minkpPlaneSlot_store {p : BitVec 64} (pl : Plane3D)
    (ha : minkpInI64Range pl.a) (hb : minkpInI64Range pl.b)
    (hc : minkpInI64Range pl.c) (hd : minkpInI64Range pl.d)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (MinkPlaneSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofInt 64 pl.a)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 pl.b)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 pl.c)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 pl.d)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    storeOk m2 i64 (p + 16#64) ∧ storeOk m3 i64 (p + 24#64) ∧
    (MinkPlaneAt p pl ⋆ R) m4 := by
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3], _, harr =>
    rw [array64_four_eq_mp] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3) ⋆ R) m := sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ := store_cell64 (BitVec.ofInt 64 pl.a) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ :=
      store_cell64 (BitVec.ofInt 64 pl.b) (fperm% m1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ :=
      store_cell64 (BitVec.ofInt 64 pl.c) (fperm% m2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ :=
      store_cell64 (BitVec.ofInt 64 pl.d) (fperm% m3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ?_⟩
    have hmArr : (array64 p [BitVec.ofInt 64 pl.a, BitVec.ofInt 64 pl.b,
        BitVec.ofInt 64 pl.c, BitVec.ofInt 64 pl.d] ⋆ R)
        (storeMem (storeMem (storeMem (storeMem m i64 p (BitVec.ofInt 64 pl.a))
          i64 (p + 8#64) (BitVec.ofInt 64 pl.b))
          i64 (p + 16#64) (BitVec.ofInt 64 pl.c))
          i64 (p + 24#64) (BitVec.ofInt 64 pl.d)) := by
      rw [array64_four_eq_mp]; exact fperm% m4
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hmArr
    exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨ha, hb, hc, hd, hA'⟩, hB'⟩

public theorem minkpNodeSlot_store {p : BitVec 64} (nd : Bsp3DNodeModel)
    (ha : minkpInI64Range nd.a) (hb : minkpInI64Range nd.b)
    (hc : minkpInI64Range nd.c) (hd : minkpInI64Range nd.d)
    (hl : nd.isLeaf < 2 ^ 64) (hs : nd.solid < 2 ^ 64)
    (hcn : nd.childNeg < 2 ^ 64) (hcp : nd.childPos < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (MinkpNodeSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofInt 64 nd.a)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 nd.b)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 nd.c)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 nd.d)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 nd.isLeaf)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 nd.solid)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 nd.childNeg)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 nd.childPos)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (MinkpNodeAt p nd ⋆ R) m8 := by
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _, harr =>
    rw [array64_eight_eq_mp] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) ⋆ R) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ := store_cell64 (BitVec.ofInt 64 nd.a) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ :=
      store_cell64 (BitVec.ofInt 64 nd.b) (fperm% m1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ :=
      store_cell64 (BitVec.ofInt 64 nd.c) (fperm% m2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ :=
      store_cell64 (BitVec.ofInt 64 nd.d) (fperm% m3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    obtain ⟨ok4, m5⟩ :=
      store_cell64 (BitVec.ofNat 64 nd.isLeaf) (fperm% m4 : (cell64 (p + 32#64) w4 ⋆ _) _)
    obtain ⟨ok5, m6⟩ :=
      store_cell64 (BitVec.ofNat 64 nd.solid) (fperm% m5 : (cell64 (p + 40#64) w5 ⋆ _) _)
    obtain ⟨ok6, m7⟩ :=
      store_cell64 (BitVec.ofNat 64 nd.childNeg) (fperm% m6 : (cell64 (p + 48#64) w6 ⋆ _) _)
    obtain ⟨ok7, m8⟩ :=
      store_cell64 (BitVec.ofNat 64 nd.childPos) (fperm% m7 : (cell64 (p + 56#64) w7 ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ?_⟩
    have hmArr : (array64 p [BitVec.ofInt 64 nd.a, BitVec.ofInt 64 nd.b,
        BitVec.ofInt 64 nd.c, BitVec.ofInt 64 nd.d, BitVec.ofNat 64 nd.isLeaf,
        BitVec.ofNat 64 nd.solid, BitVec.ofNat 64 nd.childNeg,
        BitVec.ofNat 64 nd.childPos] ⋆ R)
        (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem
          (storeMem m i64 p (BitVec.ofInt 64 nd.a))
          i64 (p + 8#64) (BitVec.ofInt 64 nd.b))
          i64 (p + 16#64) (BitVec.ofInt 64 nd.c))
          i64 (p + 24#64) (BitVec.ofInt 64 nd.d))
          i64 (p + 32#64) (BitVec.ofNat 64 nd.isLeaf))
          i64 (p + 40#64) (BitVec.ofNat 64 nd.solid))
          i64 (p + 48#64) (BitVec.ofNat 64 nd.childNeg))
          i64 (p + 56#64) (BitVec.ofNat 64 nd.childPos)) := by
      rw [array64_eight_eq_mp]; exact fperm% m8
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hmArr
    exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨ha, hb, hc, hd, hl, hs, hcn, hcp, hA'⟩, hB'⟩

private theorem bv64_step64_left_mp (k : Nat) :
    (64#64 : BitVec 64) + BitVec.ofNat 64 (64 * k) = BitVec.ofNat 64 (64 * (k + 1)) := by
  change BitVec.ofNat 64 64 + BitVec.ofNat 64 (64 * k) = _
  rw [← BitVec.ofNat_add, Nat.add_comm, ← Nat.mul_succ]

private theorem bv64_step64_right_mp (k : Nat) :
    BitVec.ofNat 64 (64 * k) + (64#64 : BitVec 64) = BitVec.ofNat 64 (64 * (k + 1)) := by
  change BitVec.ofNat 64 (64 * k) + BitVec.ofNat 64 64 = _
  rw [← BitVec.ofNat_add, ← Nat.mul_succ]

public theorem minkpNodeArrayAt_append {p : BitVec 64} (xs ys : List Bsp3DNodeModel) :
    MinkpNodeArrayAt p (xs ++ ys) =
      (MinkpNodeArrayAt p xs ⋆ MinkpNodeArrayAt (p + BitVec.ofNat 64 (64 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil => funext m; simp only [List.nil_append, MinkpNodeArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
    funext m
    have hptr : p + 64#64 + BitVec.ofNat 64 (64 * xs.length) =
        p + BitVec.ofNat 64 (64 * (xs.length + 1)) := by rw [BitVec.add_assoc, bv64_step64_left_mp]
    simp only [List.cons_append, MinkpNodeArrayAt, List.length_cons]
    rw [ih (p := p + 64#64), hptr]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem minkpNodeArrayAt_snoc {p : BitVec 64} (xs : List Bsp3DNodeModel)
    (x : Bsp3DNodeModel) :
    MinkpNodeArrayAt p (xs ++ [x]) =
      (MinkpNodeArrayAt p xs ⋆ MinkpNodeAt (p + BitVec.ofNat 64 (64 * xs.length)) x) := by
  rw [minkpNodeArrayAt_append]; simp only [MinkpNodeArrayAt]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem minkpNodeSlots_split_head {p : BitVec 64} {n : Nat} (hn : 0 < n) :
    MinkpNodeSlots p n = (MinkpNodeSlot p ⋆ MinkpNodeSlots (p + 64#64) (n - 1)) :=
  match n, hn with
  | _ + 1, _ => rfl

public theorem minkpNodeSlots_append_one {base : BitVec 64} {xs : List Bsp3DNodeModel}
    {rem : Nat} (hrem : 0 < rem) (nd : Bsp3DNodeModel)
    (ha : minkpInI64Range nd.a) (hb : minkpInI64Range nd.b)
    (hc : minkpInI64Range nd.c) (hd : minkpInI64Range nd.d)
    (hl : nd.isLeaf < 2 ^ 64) (hs : nd.solid < 2 ^ 64)
    (hcn : nd.childNeg < 2 ^ 64) (hcp : nd.childPos < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MinkpNodeArrayAt base xs ⋆
      MinkpNodeSlots (base + BitVec.ofNat 64 (64 * xs.length)) rem ⋆ R) m) :
    let p := base + BitVec.ofNat 64 (64 * xs.length)
    let m1 := storeMem m i64 p (BitVec.ofInt 64 nd.a)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 nd.b)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 nd.c)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 nd.d)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 nd.isLeaf)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 nd.solid)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 nd.childNeg)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 nd.childPos)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (MinkpNodeArrayAt base (xs ++ [nd]) ⋆
      MinkpNodeSlots (base + BitVec.ofNat 64 (64 * (xs.length + 1))) (rem - 1) ⋆ R) m8 := by
  dsimp only; rw [minkpNodeSlots_split_head hrem] at hm
  have hSl : (MinkpNodeSlot (base + BitVec.ofNat 64 (64 * xs.length)) ⋆
      (MinkpNodeArrayAt base xs ⋆
       MinkpNodeSlots (base + BitVec.ofNat 64 (64 * xs.length) + 64#64) (rem - 1) ⋆ R)) m := by
    fperm hm
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hm8⟩ :=
    minkpNodeSlot_store nd ha hb hc hd hl hs hcn hcp hSl
  refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ?_⟩
  rw [minkpNodeArrayAt_snoc]
  have hPtr : base + BitVec.ofNat 64 (64 * xs.length) + 64#64 =
      base + BitVec.ofNat 64 (64 * (xs.length + 1)) := by
    rw [BitVec.add_assoc, bv64_step64_right_mp]
  rw [← hPtr]; fperm hm8

public theorem minkpNodeSlots_append_leafIn {base : BitVec 64} {xs : List Bsp3DNodeModel}
    {rem : Nat} (hrem : 0 < rem) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MinkpNodeArrayAt base xs ⋆
      MinkpNodeSlots (base + BitVec.ofNat 64 (64 * xs.length)) rem ⋆ R) m) :
    let p := base + BitVec.ofNat 64 (64 * xs.length)
    let m1 := storeMem m i64 p (BitVec.ofInt 64 minkpLeafIn.a)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 minkpLeafIn.b)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 minkpLeafIn.c)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 minkpLeafIn.d)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 minkpLeafIn.isLeaf)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 minkpLeafIn.solid)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 minkpLeafIn.childNeg)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 minkpLeafIn.childPos)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (MinkpNodeArrayAt base (xs ++ [minkpLeafIn]) ⋆
      MinkpNodeSlots (base + BitVec.ofNat 64 (64 * (xs.length + 1))) (rem - 1) ⋆ R) m8 :=
  minkpNodeSlots_append_one hrem minkpLeafIn
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (by decide) (by decide) (by decide) (by decide) hm

public theorem minkpNodeSlots_append_leafOut {base : BitVec 64} {xs : List Bsp3DNodeModel}
    {rem : Nat} (hrem : 0 < rem) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MinkpNodeArrayAt base xs ⋆
      MinkpNodeSlots (base + BitVec.ofNat 64 (64 * xs.length)) rem ⋆ R) m) :
    let p := base + BitVec.ofNat 64 (64 * xs.length)
    let m1 := storeMem m i64 p (BitVec.ofInt 64 minkpLeafOut.a)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 minkpLeafOut.b)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 minkpLeafOut.c)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 minkpLeafOut.d)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 minkpLeafOut.isLeaf)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 minkpLeafOut.solid)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 minkpLeafOut.childNeg)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 minkpLeafOut.childPos)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (MinkpNodeArrayAt base (xs ++ [minkpLeafOut]) ⋆
      MinkpNodeSlots (base + BitVec.ofNat 64 (64 * (xs.length + 1))) (rem - 1) ⋆ R) m8 :=
  minkpNodeSlots_append_one hrem minkpLeafOut
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (by decide) (by decide) (by decide) (by decide) hm

public theorem minkpBufAt_loads {p dstPtr : BitVec 64} {cap count pad : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MinkpBufAt p dstPtr cap count pad ⋆ R) m) :
    cap < 2 ^ 64 ∧ count < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
    loadVal m i64 p = some dstPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 cap) := by
  obtain ⟨ma, mb, hu, hdj, ⟨hc, hcnt, hpd, harr⟩, hmb⟩ := sep_iff.mp hm
  have hA : (array64 p [dstPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 count,
      BitVec.ofNat 64 pad] ⋆ R) m := sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  exact ⟨hc, hcnt, hpd, by simpa using loadVal_array64 (i := 0) (by simp) hA,
    by simpa using loadVal_array64 (i := 1) (by simp) hA⟩

public theorem minkpBufAt_store_count {p dstPtr : BitVec 64} {cap count pad : Nat}
    (count' : Nat) (hc' : count' < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MinkpBufAt p dstPtr cap count pad ⋆ R) m) :
    storeOk m i64 (p + 16#64) ∧
    (MinkpBufAt p dstPtr cap count' pad ⋆ R)
      (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 count')) := by
  obtain ⟨ma, mb, hu, hdj, ⟨hc, _, hpd, harr⟩, hmb⟩ := sep_iff.mp hm
  rw [array64_four_eq_mp] at harr
  have h0 : ((cell64 p dstPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 count) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 pad)) ⋆ R) m := sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  obtain ⟨ok, m1⟩ := store_cell64 (BitVec.ofNat 64 count')
    (fperm% h0 : (cell64 (p + 16#64) (BitVec.ofNat 64 count) ⋆ _) m)
  refine ⟨ok, ?_⟩
  have hA : (array64 p [dstPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 count',
      BitVec.ofNat 64 pad] ⋆ R) (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 count')) := by
    rw [array64_four_eq_mp]; exact fperm% m1
  obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hA
  exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨hc, hc', hpd, hA'⟩, hB'⟩

public theorem minkpBufAt_store_count_rhs {p dstPtr : BitVec 64} {cap count pad : Nat}
    (count' : Nat) (hc' : count' < 2 ^ 64)
    {xs : List Bsp3DNodeModel} {slotsPtr : BitVec 64} {rem : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MinkpNodeArrayAt dstPtr xs ⋆ MinkpNodeSlots slotsPtr rem ⋆
           (MinkpBufAt p dstPtr cap count pad ⋆ R)) m) :
    storeOk m i64 (p + 16#64) ∧
    (MinkpBufAt p dstPtr cap count' pad ⋆ MinkpNodeArrayAt dstPtr xs ⋆
     MinkpNodeSlots slotsPtr rem ⋆ R)
      (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 count')) := by
  obtain ⟨ok, hm'⟩ := minkpBufAt_store_count count' hc'
    (fperm% hm : (MinkpBufAt p dstPtr cap count pad ⋆
      (MinkpNodeArrayAt dstPtr xs ⋆ MinkpNodeSlots slotsPtr rem ⋆ R)) m)
  exact ⟨ok, by fperm hm'⟩

public theorem minkp_intAbs_range {v : Int} (hv : -bsp3dCoordBound ≤ v ∧ v ≤ bsp3dCoordBound) :
    minkpInI64Range (minkpIntAbs v) ∧ 0 ≤ minkpIntAbs v ∧ minkpIntAbs v ≤ bsp3dCoordBound := by
  unfold minkpIntAbs; split
  case isTrue h =>
    have h1 : 0 ≤ -v := Int.neg_nonneg_of_nonpos (Int.le_of_lt h)
    have h2 : -v ≤ bsp3dCoordBound := Int.neg_le_of_neg_le hv.1
    exact ⟨⟨Int.le_trans (by decide) h1, Int.lt_of_le_of_lt h2 (by decide)⟩, h1, h2⟩
  case isFalse h =>
    have h1 : 0 ≤ v := Int.not_lt.mp h
    exact ⟨⟨Int.le_trans (by decide) h1, Int.lt_of_le_of_lt hv.2 (by decide)⟩, h1, hv.2⟩

private theorem intAbs_pos_of_ne0 {v : Int} (h : v ≠ 0) : 1 ≤ minkpIntAbs v := by
  unfold minkpIntAbs; split
  case isTrue hlt => exact Int.neg_le_neg (Int.le_sub_one_of_lt hlt)
  case isFalse hlt =>
    match v, Int.not_lt.mp hlt, h with
    | (0 : Nat), _, hne => exact False.elim (hne rfl)
    | (k + 1 : Nat), _, _ => exact Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le k))
private theorem int_max_ge_left (a b : Int) : a ≤ (if a < b then b else a) := by
  split
  case isTrue h => exact Int.le_of_lt h
  case isFalse => exact Int.le_refl a
private theorem int_max_ge_right (a b : Int) : b ≤ (if a < b then b else a) := by
  split
  case isTrue => exact Int.le_refl b
  case isFalse h => exact Int.not_lt.mp h
private theorem int_max_le {a b u : Int} (ha : a ≤ u) (hb : b ≤ u) :
    (if a < b then b else a) ≤ u := by split <;> assumption

private theorem supportNorm_pos_le {pl : Plane3D} (hB : pl.Bounded) (mk : Nat) :
    1 ≤ minkpSupportNorm pl mk ∧ minkpSupportNorm pl mk ≤ 786432 := by
  rcases hB with ⟨a1, a2, b1, b2, c1, c2, _, _, hNz⟩
  have ⟨_, ha0, haU⟩ := minkp_intAbs_range ⟨a1, a2⟩
  have ⟨_, hb0, hbU⟩ := minkp_intAbs_range ⟨b1, b2⟩
  have ⟨_, hc0, hcU⟩ := minkp_intAbs_range ⟨c1, c2⟩
  unfold minkpSupportNorm; dsimp only; split
  · refine ⟨?_, Int.add_le_add (Int.add_le_add haU hbU) hcU⟩
    rcases hNz with ha | hb | hc
    · simpa [Int.add_zero] using Int.add_le_add (Int.add_le_add (intAbs_pos_of_ne0 ha) hb0) hc0
    · simpa [Int.zero_add, Int.add_zero] using
        Int.add_le_add (Int.add_le_add ha0 (intAbs_pos_of_ne0 hb)) hc0
    · simpa [Int.add_zero, Int.zero_add] using
        Int.add_le_add (Int.add_le_add ha0 hb0) (intAbs_pos_of_ne0 hc)
  · refine ⟨?_, Int.le_trans (int_max_le (int_max_le haU hbU) hcU) (by decide)⟩
    rcases hNz with ha | hb | hc
    · exact Int.le_trans (intAbs_pos_of_ne0 ha)
        (Int.le_trans (int_max_ge_left _ _) (int_max_ge_left _ _))
    · exact Int.le_trans (intAbs_pos_of_ne0 hb)
        (Int.le_trans (int_max_ge_right _ _) (int_max_ge_left _ _))
    · exact Int.le_trans (intAbs_pos_of_ne0 hc) (int_max_ge_right _ _)

private theorem minkpOffsetPlane_d_inRange {pl : Plane3D} {r : Int}
    (hB : pl.Bounded) (hr : minkpValidRadius r) (mk dir : Nat) :
    minkpInI64Range (minkpOffsetPlane pl r mk dir).d := by
  have ⟨h1, hU⟩ := supportNorm_pos_le hB mk
  have hr0 : 0 ≤ r := Int.le_trans (by decide) hr.1
  have hh0 : 0 ≤ minkpSupportNorm pl mk := Int.le_trans (by decide) h1
  have hm0 : 0 ≤ r * minkpSupportNorm pl mk := Int.mul_nonneg hr0 hh0
  have hmU : r * minkpSupportNorm pl mk ≤ 206158430208 := Int.mul_le_mul hr.2 hU hh0 (by decide)
  have hd1 := hB.2.2.2.2.2.2.1; have hd2 := hB.2.2.2.2.2.2.2.1
  unfold minkpOffsetPlane; dsimp only; split
  · exact ⟨Int.le_trans (b := -bsp3dPlaneDBound + 0) (by decide) (Int.add_le_add hd1 hm0),
      Int.lt_of_le_of_lt (b := bsp3dPlaneDBound + 206158430208)
        (Int.add_le_add hd2 hmU) (by decide)⟩
  · exact ⟨Int.le_trans (b := -bsp3dPlaneDBound - 206158430208)
        (by decide) (Int.sub_le_sub hd1 hmU),
      Int.lt_of_le_of_lt (b := bsp3dPlaneDBound - 0) (Int.sub_le_sub hd2 hm0) (by decide)⟩
private theorem planeD_inRange {pl : Plane3D} (hB : pl.Bounded) : minkpInI64Range pl.d :=
  ⟨Int.le_trans (by decide) hB.2.2.2.2.2.2.1, Int.lt_of_le_of_lt hB.2.2.2.2.2.2.2.1 (by decide)⟩

public theorem minkp_sup_le0_implies_not_bnd {pl : Plane3D} {mk : Nat} {hBv : BitVec 64}
    (hMk : mk ≤ 1) (hLe0 : hBv.toInt ≤ 0)
    (hOk : (pl.Bounded ∧ mk ≤ 1) → hBv = BitVec.ofInt 64 (minkpSupportNorm pl mk)) :
    ¬ pl.Bounded := fun hB => by
  have ⟨h1, hU⟩ := supportNorm_pos_le hB mk
  have hHR : minkpInI64Range (minkpSupportNorm pl mk) :=
    ⟨Int.le_trans (by decide) h1, Int.lt_of_le_of_lt hU (by decide)⟩
  have hEq := congrArg BitVec.toInt (hOk ⟨hB, hMk⟩)
  rw [bv64_ofInt_toInt_mp hHR] at hEq
  exact Int.not_lt.mpr (hEq ▸ hLe0) (Int.lt_of_lt_of_le (by decide) h1)

public theorem minkp_sup_gt0_implies_bnd {pl : Plane3D} {mk : Nat} {hBv : BitVec 64}
    (hGt0 : 0 < hBv.toInt)
    (hFail : ¬ (pl.Bounded ∧ mk ≤ 1) → hBv = BitVec.ofInt 64 (-1)) :
    pl.Bounded ∧ mk ≤ 1 := by
  apply Classical.byContradiction; intro hNot
  have hEq := congrArg BitVec.toInt (hFail hNot)
  rw [bv64_ofInt_toInt_mp ⟨by decide, by decide⟩] at hEq
  exact absurd (hEq ▸ hGt0) (by decide)

public theorem minkp_nonzero_of_or_ne {pl : Plane3D}
    (hNe : ((BitVec.ofInt 64 pl.a ||| BitVec.ofInt 64 pl.b) ||| BitVec.ofInt 64 pl.c) ≠ 0#64) :
    pl.NonZero := by
  apply Classical.byContradiction; intro hAll; apply hNe
  have ha : pl.a = 0 := Classical.not_not.mp fun h => hAll (Or.inl h)
  have hb : pl.b = 0 := Classical.not_not.mp fun h => hAll (Or.inr (Or.inl h))
  have hc : pl.c = 0 := Classical.not_not.mp fun h => hAll (Or.inr (Or.inr h))
  rw [ha, hb, hc]; rfl

public theorem minkp_not_nonzero_of_or_eq {pl : Plane3D}
    (haR : minkpInI64Range pl.a) (hbR : minkpInI64Range pl.b) (hcR : minkpInI64Range pl.c)
    (hEq : ((BitVec.ofInt 64 pl.a ||| BitVec.ofInt 64 pl.b) ||| BitVec.ofInt 64 pl.c) = 0#64) :
    ¬ pl.NonZero := by
  have ⟨ha0, hb0, hc0⟩ := (bv64_or3_eq_zero_iff_mp _ _ _).mp hEq
  rintro (h | h | h)
  · exact h ((bv64_ofInt_eq_zero_iff_mp haR).mp ha0)
  · exact h ((bv64_ofInt_eq_zero_iff_mp hbR).mp hb0)
  · exact h ((bv64_ofInt_eq_zero_iff_mp hcR).mp hc0)

public theorem minkp_open_false_of_ite_eq0 {b : Bool}
    (h : (if b = true then (1 : BitVec 64) else (0 : BitVec 64)) = (0 : BitVec 64)) :
    b = false := by cases b with | false => rfl | true => simp at h

public theorem minkp_open_true_of_ite_ne0 {b : Bool}
    (h : (if b = true then (1 : BitVec 64) else (0 : BitVec 64)) ≠ (0 : BitVec 64)) :
    b = true := by cases b with | false => simp at h | true => rfl

private theorem bv64_toNat_eq1_of_ne0 {x : BitVec 64} (hle : x.toNat ≤ 1) (hne : x ≠ 0) :
    x.toNat = 1 := by
  match hn : x.toNat, hle with
  | 0, _ => exact False.elim (hne (BitVec.eq_of_toNat_eq hn)) | 1, _ => rfl
private theorem bv64_toNat_eq0_of_ne1 {x : BitVec 64} (hle : x.toNat ≤ 1) (hne : x ≠ 1) :
    x.toNat = 0 := by
  match hn : x.toNat, hle with
  | 0, _ => rfl | 1, _ => exact False.elim (hne (BitVec.eq_of_toNat_eq hn))
private theorem bv64_toNat_eq2_of_ne01 {x : BitVec 64} (hle : x.toNat ≤ 2)
    (h0 : x ≠ 0) (h1 : x ≠ 1) : x.toNat = 2 := by
  match hn : x.toNat, hle with
  | 0, _ => exact False.elim (h0 (BitVec.eq_of_toNat_eq hn))
  | 1, _ => exact False.elim (h1 (BitVec.eq_of_toNat_eq hn)) | 2, _ => rfl
private theorem bv64_slt_lo_fail {x : BitVec 64} (lo : BitVec 64) (h : x.slt lo = true)
    (hle : lo.toInt ≤ x.toInt) : False := Int.not_lt.mpr hle (BitVec.slt_iff_toInt_lt.mp h)
private theorem bv64_slt_hi_fail {x : BitVec 64} (hi : BitVec 64) (h : hi.slt x = true)
    (hle : x.toInt ≤ hi.toInt) : False := Int.not_lt.mpr hle (BitVec.slt_iff_toInt_lt.mp h)
private theorem bv64_validRadius_of_slt_false (x : BitVec 64)
    (hlo : x.slt 1 = false) (hhi : (262144 : BitVec 64).slt x = false) : minkpValidRadius x.toInt :=
  ⟨bv64_slt_false_iff_mp.mp hlo, bv64_slt_false_iff_mp.mp hhi⟩
private theorem cap_ult_fail {n c cap : Nat} (hCap64 : cap < 2 ^ 64)
    (hnc64 : n + c < 2 ^ 64) (hlt : cap % 2 ^ 64 < (n + c) % 2 ^ 64) (hle : n + c ≤ cap) : False :=
  Nat.not_lt.mpr hle (by rwa [Nat.mod_eq_of_lt hCap64, Nat.mod_eq_of_lt hnc64] at hlt)
private theorem cap_ult_ok {n c cap : Nat} (hCap64 : cap < 2 ^ 64)
    (hnc64 : n + c < 2 ^ 64) (hnlt : ¬ cap % 2 ^ 64 < (n + c) % 2 ^ 64) : n + c ≤ cap :=
  Nat.le_of_not_lt (by rwa [Nat.mod_eq_of_lt hCap64, Nat.mod_eq_of_lt hnc64] at hnlt)
private theorem roArr_len_lt64 {base : BitVec 64} {planes : List Plane3D} {m : Mem 64}
    (h : MinkPlaneRoArrayAt base planes m) : planes.length < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h.1 (by decide)
private theorem ofNat64_eq0_fail {n : Nat} (hLen64 : (BitVec.ofNat 64 n).toNat = n)
    (h0 : BitVec.ofNat 64 n = 0) (hpos : 0 < n) : False :=
  Nat.ne_of_gt hpos (hLen64 ▸ congrArg BitVec.toNat h0)
private theorem ofNat64_pos_of_ne0 {n : Nat} (h : BitVec.ofNat 64 n ≠ 0) : 0 < n :=
  Nat.pos_of_ne_zero fun hz => h (hz ▸ rfl)
private theorem loop_step_toNat {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1#64).toNat = i.toNat + 1 :=
  bv64_add1_toNat_mp (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) hn)
private theorem loop_measure_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    n - (i + 1#64).toNat < n - i.toNat :=
  loop_step_toNat hi hn ▸ Nat.sub_succ_lt_self n i.toNat hi
private theorem loop_inv_step {i : BitVec 64} {n : Nat} {P : (k : Nat) → k < n → Prop}
    (hi : i.toNat < n) (hn : n < 2 ^ 64)
    (hPre : ∀ (k : Nat) (_ : k < i.toNat) (hkL : k < n), P k hkL) (hCur : P i.toNat hi) :
    (i + 1#64).toNat ≤ n ∧ ∀ (k : Nat) (_ : k < (i + 1#64).toNat) (hkL : k < n), P k hkL := by
  rw [loop_step_toNat hi hn]; refine ⟨Nat.succ_le_of_lt hi, fun k hk hkL => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
  · exact hPre k hlt hkL
  · exact hCur
private theorem loop_exit_eq {i : BitVec 64} {n : Nat} (hiLe : i.toNat ≤ n)
    (hLen64 : (BitVec.ofNat 64 n).toNat = n) (hNotLt : ¬ i.toNat < (BitVec.ofNat 64 n).toNat) :
    i.toNat = n := Nat.le_antisymm hiLe (Nat.le_of_not_lt (hLen64 ▸ hNotLt))
private theorem bv64_add_small_toNat {n c : Nat} (hn : n ≤ minkpMaxPlanes) (hc : c ≤ 2) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 c).toNat = n + c := by
  have hn64 : n < 2 ^ 64 := Nat.lt_of_le_of_lt hn (by decide)
  have hc64 : c < 2 ^ 64 := Nat.lt_of_le_of_lt hc (by decide)
  have hsum : n + c < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add hn hc) (by decide)
  rw [BitVec.toNat_add, bv64_ofNat_toNat_mp hn64, bv64_ofNat_toNat_mp hc64, Nat.mod_eq_of_lt hsum]
private theorem bv64_add_small_eq {n c : Nat} (hn : n ≤ minkpMaxPlanes) (hc : c ≤ 2) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 c = BitVec.ofNat 64 (n + c) :=
  BitVec.eq_of_toNat_eq (by
    rw [bv64_add_small_toNat hn hc,
        bv64_ofNat_toNat_mp (Nat.lt_of_le_of_lt (Nat.add_le_add hn hc) (by decide))])
private theorem cap_sub_pos_of_lt {i n cap : Nat} (hi : i < n) (hCap : n + 2 ≤ cap) :
    0 < cap - i :=
  Nat.sub_pos_of_lt
    (Nat.lt_of_lt_of_le (Nat.lt_trans hi (Nat.lt_add_of_pos_right (by decide))) hCap)
private theorem cap_sub_n_pos {n cap : Nat} (hCap : n + 2 ≤ cap) : 0 < cap - n :=
  Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hCap)
private theorem cap_sub_n1_pos {n cap : Nat} (hCap : n + 2 ≤ cap) : 0 < cap - n - 1 := by
  rw [Nat.sub_sub]; exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self (n + 1)) hCap)
private theorem coord_sub_inRange {x r : Int} (hx1 : -bsp3dCoordBound ≤ x)
    (hx2 : x ≤ bsp3dCoordBound) (hr : minkpValidRadius r) : minkpInI64Range (x - r) :=
  ⟨Int.le_trans (by decide) (Int.sub_le_sub hx1 hr.2),
   Int.lt_of_le_of_lt (Int.sub_le_sub hx2 hr.1) (by decide)⟩
private theorem coord_add_inRange {x r : Int} (hx1 : -bsp3dCoordBound ≤ x)
    (hx2 : x ≤ bsp3dCoordBound) (hr : minkpValidRadius r) : minkpInI64Range (x + r) :=
  ⟨Int.le_trans (by decide) (Int.add_le_add hx1 hr.1),
   Int.lt_of_le_of_lt (Int.add_le_add hx2 hr.2) (by decide)⟩
private theorem coord_neg_inRange {x : Int} (hx1 : -bsp3dCoordBound ≤ x)
    (hx2 : x ≤ bsp3dCoordBound) : minkpInI64Range (-x) :=
  ⟨Int.le_trans (by decide) (Int.neg_le_neg hx2),
   Int.lt_of_le_of_lt (Int.neg_le_of_neg_le hx1) (by decide)⟩

/-! ## 2. `brep_minkp_support_norm_wp` (`1`) -/

public theorem brep_minkp_support_norm_wp (Γ : Env) :
    ∀ xs m Q X, brepMinkpSupportNormSpec xs m Q X →
      Func.wp Γ brep_minkp_support_norm.body xs m Q X := by
  dsimp only [brep_minkp_support_norm]
  rintro ⟨plPtr, mkBv, ⟨⟩⟩ m Q X ⟨pl, hPl, hQ⟩
  rcases hPl with ⟨haR, hbR, hcR, hdR, la, lb, lc, ld⟩
  have h0R : minkpInI64Range 0 := ⟨by decide, by decide⟩
  have hNeg1 : (0#64 : BitVec 64) - 1#64 = BitVec.ofInt 64 (-1) := rfl
  have hFail : ¬ (pl.Bounded ∧ mkBv.toNat ≤ 1) → Q (0#64 - 1#64, ()) m :=
    fun hN => hQ _ (fun h => False.elim (hN h)) (fun _ => hNeg1)
  have hOk : ∀ rc, (pl.Bounded ∧ mkBv.toNat ≤ 1) →
      rc = BitVec.ofInt 64 (minkpSupportNorm pl mkBv.toNat) → Q (rc, ()) m :=
    fun rc hP hEq => hQ rc (fun _ => hEq) (fun hN => False.elim (hN hP))
  clear hQ
  dsimp only [Func.wp, brep_minkp_support_norm_body]
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun ⟨_, hmk⟩ => Nat.not_lt.mpr hmk (by assumption)
  ftactic =>
  have hMkLe : mkBv.toNat ≤ 1 := Nat.le_of_not_lt (by assumption)
  sym =>
  ftactic => apply wp_load64_mp la
  fsteps_nogrp; ftactic => apply wp_load64_mp lb
  fsteps_nogrp; ftactic => apply wp_load64_mp lc
  fsteps_nogrp; ftactic => apply wp_load64_mp ld
  fsteps_nogrp
  · ftactic => exact hFail fun ⟨hB, _⟩ => bv64_coord_fail_mp haR (by assumption) ⟨hB.1, hB.2.1⟩
  · ftactic =>
      exact hFail fun ⟨hB, _⟩ => bv64_coord_fail_mp hbR (by assumption) ⟨hB.2.2.1, hB.2.2.2.1⟩
  · ftactic =>
      exact hFail fun ⟨hB, _⟩ =>
        bv64_coord_fail_mp hcR (by assumption) ⟨hB.2.2.2.2.1, hB.2.2.2.2.2.1⟩
  · ftactic =>
      exact hFail fun ⟨hB, _⟩ =>
        minkp_not_nonzero_of_or_eq haR hbR hcR (by assumption) hB.2.2.2.2.2.2.2.2
  · ftactic =>
      exact hFail fun ⟨hB, _⟩ =>
        bv64_planeD_fail_mp hdR (by assumption) ⟨hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1⟩
  ftactic =>
  rename_i hga hgb hgc hgnz
  have haB := bv64_coord_ok_mp haR hga; have hbB := bv64_coord_ok_mp hbR hgb
  have hcB := bv64_coord_ok_mp hcR hgc; have hdB := bv64_planeD_ok_mp hdR (by assumption)
  have hNz := minkp_nonzero_of_or_ne hgnz
  have hPlBnd : pl.Bounded := ⟨haB.1, haB.2, hbB.1, hbB.2, hcB.1, hcB.2, hdB.1, hdB.2, hNz⟩
  have haaR := (minkp_intAbs_range haB).1; have habR := (minkp_intAbs_range hbB).1
  have hacR := (minkp_intAbs_range hcB).1
  apply wp_join_group (ts := [i64])
    (P := fun (v, ()) m1 => m = m1 ∧ v = BitVec.ofInt 64 (minkpIntAbs pl.a))
  · rintro _Ja ⟨aaV, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
    sym =>
    fsteps_nogrp; ftactic =>
    apply wp_join_group (ts := [i64])
      (P := fun (v, ()) m2 => m = m2 ∧ v = BitVec.ofInt 64 (minkpIntAbs pl.b))
    · rintro _Jb ⟨abV, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
      sym =>
      fsteps_nogrp; ftactic =>
      apply wp_join_group (ts := [i64])
        (P := fun (v, ()) m3 => m = m3 ∧ v = BitVec.ofInt 64 (minkpIntAbs pl.c))
      · rintro _Jc ⟨acV, ⟨⟩⟩ m3 ⟨rfl, rfl⟩
        sym =>
        fsteps_nogrp
        · ftactic =>
            have hMk0 : mkBv.toNat = 0 := congrArg BitVec.toNat (by assumption : mkBv = 0)
            exact hOk _ ⟨hPlBnd, hMkLe⟩ (by
              rw [bv64_ofInt_add_mp, bv64_ofInt_add_mp]; unfold minkpSupportNorm; simp [hMk0])
        ftactic =>
        have hMk1 : mkBv.toNat = 1 := bv64_toNat_eq1_of_ne0 hMkLe (by assumption)
        let m1Val : Int :=
          if minkpIntAbs pl.a < minkpIntAbs pl.b then minkpIntAbs pl.b else minkpIntAbs pl.a
        have hm1R : minkpInI64Range m1Val := by dsimp only [m1Val]; split <;> assumption
        apply wp_join_group (ts := [i64])
          (P := fun (v, ()) m4 => m = m4 ∧ v = BitVec.ofInt 64 m1Val)
        · rintro _Jm1 ⟨m1V, ⟨⟩⟩ m4 ⟨rfl, rfl⟩
          sym =>
          fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64])
            (P := fun (v, ()) m5 => m = m5 ∧ v = BitVec.ofInt 64 (minkpSupportNorm pl 1))
          · rintro _Jm2 ⟨m2V, ⟨⟩⟩ m5 ⟨rfl, rfl⟩
            sym =>
            fsteps_nogrp; ftactic => exact hOk _ ⟨hPlBnd, hMkLe⟩ (by rw [hMk1])
          · intro Jm2 hJm2
            sym =>
            fsteps
            · ftactic =>
                have hLt := (bv64_ofInt_slt_true_iff_mp hm1R hacR).mp (by assumption)
                refine ⟨rfl, ?_⟩; unfold minkpSupportNorm
                simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                dsimp only [m1Val] at hLt ⊢; simp only [hLt, ↓reduceIte]
            · ftactic =>
                have hGe := (bv64_ofInt_slt_false_iff_mp hm1R hacR).mp (by assumption)
                refine ⟨rfl, ?_⟩; unfold minkpSupportNorm
                simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                dsimp only [m1Val] at hGe ⊢; simp only [Int.not_lt.mpr hGe, ↓reduceIte]
        · intro Jm1 hJm1
          sym =>
          fsteps
          · ftactic =>
              exact ⟨rfl, by
                simp [m1Val, (bv64_ofInt_slt_true_iff_mp haaR habR).mp (by assumption)]⟩
          · ftactic =>
              exact ⟨rfl, by simp [m1Val,
                Int.not_lt.mpr ((bv64_ofInt_slt_false_iff_mp haaR habR).mp (by assumption))]⟩
      · intro Jc hJc
        sym =>
        fsteps
        · ftactic =>
            have hLt := (bv64_ofInt_slt_true_iff_mp hcR h0R).mp (by assumption)
            exact ⟨rfl, by rw [bv64_zero_sub_ofInt_mp]; unfold minkpIntAbs; simp [hLt]⟩
        · ftactic =>
            exact ⟨rfl, by unfold minkpIntAbs; simp [Int.not_lt.mpr
              ((bv64_ofInt_slt_false_iff_mp hcR h0R).mp (by assumption))]⟩
    · intro Jb hJb
      sym =>
      fsteps
      · ftactic =>
          have hLt := (bv64_ofInt_slt_true_iff_mp hbR h0R).mp (by assumption)
          exact ⟨rfl, by rw [bv64_zero_sub_ofInt_mp]; unfold minkpIntAbs; simp [hLt]⟩
      · ftactic =>
          exact ⟨rfl, by unfold minkpIntAbs; simp [Int.not_lt.mpr
            ((bv64_ofInt_slt_false_iff_mp hbR h0R).mp (by assumption))]⟩
  · intro Ja hJa
    sym =>
    fsteps
    · ftactic =>
        have hLt := (bv64_ofInt_slt_true_iff_mp haR h0R).mp (by assumption)
        exact ⟨rfl, by rw [bv64_zero_sub_ofInt_mp]; unfold minkpIntAbs; simp [hLt]⟩
    · ftactic =>
        exact ⟨rfl, by unfold minkpIntAbs; simp [Int.not_lt.mpr
          ((bv64_ofInt_slt_false_iff_mp haR h0R).mp (by assumption))]⟩

/-! ## 3. `brep_minkp_offset_plane_linf_wp` (`2`) -/

public theorem brep_minkp_offset_plane_linf_wp (Γ : Env)
    (hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec) :
    ∀ xs m Q X, brepMinkpOffsetPlaneLinfSpec xs m Q X →
      Func.wp Γ brep_minkp_offset_plane_linf.body xs m Q X := by
  dsimp only [brep_minkp_offset_plane_linf]
  rintro ⟨inPtr, rBv, mkBv, dirBv, outPtr, ⟨⟩⟩ m Q X ⟨pl, R, hm0, hRro, hQ⟩
  have hPlRo := minkpPlaneRoAt_frame hm0 hRro
  let P := minkpOffsetPlaneOk pl rBv.toInt mkBv.toNat dirBv.toNat
  have hFail6 : ¬ P → Q (6#64, ()) m :=
    fun hN => hQ 6#64 m (Or.inr rfl) (fail6_iff_mp hN) (fun h => absurd h (by decide))
      (fun _ => rfl)
  have hOkRet : ∀ m', P →
    (MinkPlaneAt outPtr (minkpOffsetPlane pl rBv.toInt mkBv.toNat dirBv.toNat) ⋆ R) m' →
      Q (1#64, ()) m' :=
    fun m' hP hm' => hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩ (fun _ => hm')
      (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_minkp_offset_plane_linf_body]
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail6 fun h => Nat.not_lt.mpr h.2.2.2.1 (by assumption)
  · ftactic => exact hFail6 fun h => bv64_slt_lo_fail 1 (by assumption) h.2.1.1
  · ftactic => exact hFail6 fun h => bv64_slt_hi_fail 262144 (by assumption) h.2.1.2
  ftactic =>
  have hDirLe : dirBv.toNat ≤ 1 := Nat.le_of_not_lt (by assumption)
  have hrOk : minkpValidRadius rBv.toInt :=
    bv64_validRadius_of_slt_false rBv (by assumption) (by assumption)
  apply wp_call_of_spec; apply hSup; dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
  refine ⟨pl, hPlRo, fun hBv hOkSup hFailSup => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hFail6 fun h =>
        minkp_sup_le0_implies_not_bnd h.2.2.1 (bv64_sle0_mp (by assumption)) hOkSup h.1
  ftactic =>
  have hPlMk := minkp_sup_gt0_implies_bnd (bv64_sgt0_mp (by assumption)) hFailSup
  have hEqH : hBv = BitVec.ofInt 64 (minkpSupportNorm pl mkBv.toNat) := hOkSup hPlMk
  rcases hPlRo with ⟨haR, hbR, hcR, _, la, lb, lc, ld⟩
  let outPl := minkpOffsetPlane pl rBv.toInt mkBv.toNat dirBv.toNat
  have hOutDR : minkpInI64Range outPl.d :=
    minkpOffsetPlane_d_inRange hPlMk.1 hrOk mkBv.toNat dirBv.toNat
  sym =>
  ftactic => apply wp_load64_mp la
  fsteps_nogrp; ftactic => apply wp_load64_mp lb
  fsteps_nogrp; ftactic => apply wp_load64_mp lc
  fsteps_nogrp; ftactic => apply wp_load64_mp ld
  fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := [i64]) (P := fun (dv, ()) m1 => m = m1 ∧ dv = BitVec.ofInt 64 outPl.d)
  · rintro _Jd ⟨dNewV, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
    sym =>
    fsteps_nogrp
    · ftactic =>
        exact hFail6 fun h => bv64_planeD_fail_mp hOutDR (by assumption)
          ⟨h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ftactic =>
    have hOkD := bv64_planeD_ok_mp hOutDR (by assumption)
    have hOutBnd : outPl.Bounded := by
      rcases hPlMk.1 with ⟨a1, a2, b1, b2, c1, c2, _, _, hnz⟩
      exact ⟨a1, a2, b1, b2, c1, c2, hOkD.1, hOkD.2, hnz⟩
    obtain ⟨ok0, ok1, ok2, ok3, hm4⟩ := minkpPlaneSlot_store outPl haR hbR hcR hOutDR hm0
    sym =>
    ftactic => apply wp_store64_mp ok0
    fsteps_nogrp; ftactic => apply wp_store64_mp ok1
    fsteps_nogrp; ftactic => apply wp_store64_mp ok2
    fsteps_nogrp; ftactic => apply wp_store64_mp ok3
    fsteps_nogrp; ftactic => exact hOkRet _ ⟨hPlMk.1, hrOk, hPlMk.2, hDirLe, hOutBnd⟩ hm4
  · intro Jd hJd
    sym =>
    fsteps
    · ftactic =>
        have hD1 : dirBv.toNat = 1 := congrArg BitVec.toNat (by assumption : dirBv = 1)
        refine ⟨rfl, ?_⟩
        rw [hEqH, ← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_mul_mp, bv64_ofInt_sub_mp]
        dsimp only [outPl]; unfold minkpOffsetPlane; simp [hD1]
    · ftactic =>
        have hD0 : dirBv.toNat = 0 := bv64_toNat_eq0_of_ne1 hDirLe (by assumption)
        refine ⟨rfl, ?_⟩
        rw [hEqH, ← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_mul_mp, bv64_ofInt_add_mp]
        dsimp only [outPl]; unfold minkpOffsetPlane; simp [hD0]

/-! ## 4. `brep_minkp_check_offset_planes_wp` (`3`) -/

public theorem brep_minkp_check_offset_planes_wp (Γ : Env)
    (hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec) :
    ∀ xs m Q X, brepMinkpCheckOffsetPlanesSpec xs m Q X →
      Func.wp Γ brep_minkp_check_offset_planes.body xs m Q X := by
  dsimp only [brep_minkp_check_offset_planes]
  rintro ⟨planesPtr, nBv, rBv, mkBv, dirBv, omBv, ⟨⟩⟩ m Q X ⟨planes, rfl, hArr, hQ⟩
  have hLenLt64 := roArr_len_lt64 hArr
  have hLen64 := bv64_ofNat_toNat_mp hLenLt64
  let P := minkpOffsetPlanesOk planes rBv.toInt mkBv.toNat dirBv.toNat omBv.toNat
  have hFail6 : ¬ P → Q (6#64, ()) m := fun hN => hQ 6#64 (Or.inr rfl) (fail6_iff_mp hN)
  have hOkRet : P → Q (1#64, ()) m := fun hP => hQ 1#64 (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩
  clear hQ
  dsimp only [Func.wp, brep_minkp_check_offset_planes_body]
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail6 fun h => ofNat64_eq0_fail hLen64 (by assumption) h.1
  · ftactic => exact hFail6 fun h => Nat.not_lt.mpr h.2.1 (hLen64 ▸ by assumption)
  · ftactic => exact hFail6 fun h => Nat.not_lt.mpr h.2.2.2.2.1 (by assumption)
  · ftactic => exact hFail6 fun h => bv64_slt_lo_fail 1 (by assumption) h.2.2.1.1
  · ftactic => exact hFail6 fun h => bv64_slt_hi_fail 262144 (by assumption) h.2.2.1.2
  · ftactic => exact hFail6 fun h => Nat.not_lt.mpr h.2.2.2.1 (by assumption)
  ftactic =>
  have hLenPos : 0 < planes.length := ofNat64_pos_of_ne0 (by assumption)
  have hLenMax : planes.length ≤ minkpMaxPlanes := Nat.le_of_not_lt (hLen64 ▸ by assumption)
  have hDirLe : dirBv.toNat ≤ 1 := Nat.le_of_not_lt (by assumption)
  have hMkLe : mkBv.toNat ≤ 1 := Nat.le_of_not_lt (by assumption)
  have hrOk : minkpValidRadius rBv.toInt :=
    bv64_validRadius_of_slt_false rBv (by assumption) (by assumption)
  floop_inv
    (inv := fun (i, ()) ml =>
      ml = m ∧ i.toNat ≤ planes.length ∧
      ∀ (k : Nat) (hk : k < i.toNat) (hkL : k < planes.length),
        (planes[k]'hkL).Bounded ∧
        (minkpMaskedPlane (planes[k]'hkL) rBv.toInt mkBv.toNat dirBv.toNat omBv.toNat k).Bounded)
    (μ := fun (i, ()) => planes.length - i.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hk _ => False.elim (Nat.not_lt_zero _ hk)⟩
  rename_i ih hiLe hPre
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt : i.toNat < planes.length := hLen64 ▸ by assumption
      have hPlRo := minkpPlaneRoArr_at_bv hArr i hiLt
      let curPl := planes[i.toNat]'hiLt
      apply wp_call_of_spec; apply hSup; dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
      refine ⟨curPl, hPlRo, fun hBv hOkSup hFailSup => ?_⟩
      sym =>
      fsteps_nogrp
      · ftactic =>
          exact hFail6 fun h =>
            minkp_sup_le0_implies_not_bnd hMkLe (bv64_sle0_mp (by assumption)) hOkSup
              (h.2.2.2.2.2 i.toNat hiLt).1
      ftactic =>
      have hCurBnd : curPl.Bounded :=
        (minkp_sup_gt0_implies_bnd (bv64_sgt0_mp (by assumption)) hFailSup).1
      have hEqH : hBv = BitVec.ofInt 64 (minkpSupportNorm curPl mkBv.toNat) :=
        hOkSup ⟨hCurBnd, hMkLe⟩
      apply wp_join_group (ts := [i64])
        (P := fun (ov, ()) m1 =>
          m = m1 ∧
            ov = if minkpIsOpenFace omBv.toNat i.toNat then (1 : BitVec 64) else (0 : BitVec 64))
      · rintro _Jo ⟨ov, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        apply wp_join_group (ts := [])
          (P := fun () m2 =>
            m = m2 ∧
              (minkpMaskedPlane curPl rBv.toInt mkBv.toNat dirBv.toNat omBv.toNat i.toNat).Bounded)
        · rintro _Ji ⟨⟩ m2 ⟨rfl, hMaskBnd⟩
          sym =>
          fsteps_nogrp
          · ftactic => exact loop_measure_dec hiLt hLenLt64
          ftactic => exact ⟨rfl, loop_inv_step hiLt hLenLt64 hPre ⟨hCurBnd, hMaskBnd⟩⟩
        · intro Ji hJi
          sym =>
          fsteps_nogrp
          · ftactic =>
              have hClosed : minkpIsOpenFace omBv.toNat i.toNat = false :=
                minkp_open_false_of_ite_eq0 (by assumption)
              rcases hPlRo with ⟨_, _, _, _, _, _, _, ld⟩
              let offPl := minkpOffsetPlane curPl rBv.toInt mkBv.toNat dirBv.toNat
              have hOffDR : minkpInI64Range offPl.d :=
                minkpOffsetPlane_d_inRange hCurBnd hrOk mkBv.toNat dirBv.toNat
              sym =>
              ftactic => apply wp_load64_mp ld
              fsteps_nogrp; ftactic =>
              apply wp_join_group (ts := [i64])
                (P := fun (dv, ()) m2 => m = m2 ∧ dv = BitVec.ofInt 64 offPl.d)
              · rintro _Jd ⟨dV, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
                sym =>
                fsteps_nogrp
                · ftactic =>
                    apply hFail6; have hBadD := bv64_planeD_fail_mp hOffDR (by assumption)
                    intro h; have hMB := (h.2.2.2.2.2 i.toNat hiLt).2
                    unfold minkpMaskedPlane at hMB
                    simp only [hClosed, Bool.false_eq_true, ↓reduceIte] at hMB
                    exact hBadD ⟨hMB.2.2.2.2.2.2.1, hMB.2.2.2.2.2.2.2.1⟩
                ftactic =>
                have hOkD := bv64_planeD_ok_mp hOffDR (by assumption)
                have hOffBnd : offPl.Bounded := by
                  rcases hCurBnd with ⟨a1, a2, b1, b2, c1, c2, _, _, hnz⟩
                  exact ⟨a1, a2, b1, b2, c1, c2, hOkD.1, hOkD.2, hnz⟩
                refine ⟨rfl, ?_⟩
                unfold minkpMaskedPlane; simp only [hClosed, Bool.false_eq_true, ↓reduceIte]
                exact hOffBnd
              · intro Jd hJd
                sym =>
                fsteps
                · ftactic =>
                    have hD1 : dirBv.toNat = 1 := congrArg BitVec.toNat (by assumption : dirBv = 1)
                    refine ⟨rfl, ?_⟩
                    rw [hEqH, ← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_mul_mp, bv64_ofInt_sub_mp]
                    dsimp only [offPl]; unfold minkpOffsetPlane; simp [hD1]; rfl
                · ftactic =>
                    have hD0 : dirBv.toNat = 0 := bv64_toNat_eq0_of_ne1 hDirLe (by assumption)
                    refine ⟨rfl, ?_⟩
                    rw [hEqH, ← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_mul_mp, bv64_ofInt_add_mp]
                    dsimp only [offPl]; unfold minkpOffsetPlane; simp [hD0]; rfl
          · ftactic =>
              have hOpen : minkpIsOpenFace omBv.toNat i.toNat = true :=
                minkp_open_true_of_ite_ne0 (by assumption)
              refine ⟨rfl, ?_⟩
              unfold minkpMaskedPlane; simp only [hOpen, ↓reduceIte]; exact hCurBnd
      · intro Jo hJo
        sym =>
        fsteps
        · ftactic => exact ⟨rfl, bv64_open_mask_bit_mp omBv i (by assumption)⟩
        · ftactic =>
            refine ⟨rfl, ?_⟩; unfold minkpIsOpenFace
            simp [show ¬ i.toNat < 64 from by assumption]
  ftactic =>
  have hiEnd := loop_exit_eq hiLe hLen64 (by assumption)
  exact hOkRet ⟨hLenPos, hLenMax, hrOk, hMkLe, hDirLe, fun k hk => hPre k (hiEnd ▸ hk) hk⟩

/-! ## 5. `brep_minkp_check_hspace_bounds_wp` (`4`) -/

public theorem brep_minkp_check_hspace_bounds_wp (Γ : Env)
    (hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec) :
    ∀ xs m Q X, brepMinkpCheckHspaceBoundsSpec xs m Q X →
      Func.wp Γ brep_minkp_check_hspace_bounds.body xs m Q X := by
  dsimp only [brep_minkp_check_hspace_bounds]
  rintro ⟨planesPtr, nBv, witPtr, ⟨⟩⟩ m Q X ⟨planes, wit, rfl, hArr, hWit, hQ⟩
  have hLenLt64 := roArr_len_lt64 hArr
  have hLen64 := bv64_ofNat_toNat_mp hLenLt64
  rcases hWit with ⟨hxR, hyR, hzR, _, lx, ly, lz, _⟩
  let P := MinkpHspaceBoundsOk planes wit.pt
  have hFail6 : ¬ P → Q (6#64, ()) m := fun hN => hQ 6#64 (Or.inr rfl) (fail6_iff_mp hN)
  have hOkRet : P → Q (1#64, ()) m := fun hP => hQ 1#64 (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩
  clear hQ
  dsimp only [Func.wp, brep_minkp_check_hspace_bounds_body]
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail6 fun h => ofNat64_eq0_fail hLen64 (by assumption) h.1
  · ftactic => exact hFail6 fun h => Nat.not_lt.mpr h.2.1 (hLen64 ▸ by assumption)
  ftactic =>
  have hLenPos : 0 < planes.length := ofNat64_pos_of_ne0 (by assumption)
  have hLenMax : planes.length ≤ minkpMaxPlanes := Nat.le_of_not_lt (hLen64 ▸ by assumption)
  sym =>
  ftactic => apply wp_load64_mp lx
  fsteps_nogrp; ftactic => apply wp_load64_mp ly
  fsteps_nogrp; ftactic => apply wp_load64_mp lz
  fsteps_nogrp
  · ftactic =>
      exact hFail6 fun hp => bv64_coord_fail_mp hxR (by assumption) ⟨hp.2.2.1.1, hp.2.2.1.2.1⟩
  · ftactic =>
      exact hFail6 fun hp =>
        bv64_coord_fail_mp hyR (by assumption) ⟨hp.2.2.1.2.2.1, hp.2.2.1.2.2.2.1⟩
  · ftactic =>
      exact hFail6 fun hp =>
        bv64_coord_fail_mp hzR (by assumption) ⟨hp.2.2.1.2.2.2.2.1, hp.2.2.1.2.2.2.2.2⟩
  ftactic =>
  rename_i hgx hgy
  have hxB := bv64_coord_ok_mp hxR hgx; have hyB := bv64_coord_ok_mp hyR hgy
  have hzB := bv64_coord_ok_mp hzR (by assumption)
  have hPtBnd : wit.pt.Bounded := ⟨hxB.1, hxB.2, hyB.1, hyB.2, hzB.1, hzB.2⟩
  floop_inv
    (inv := fun (i, ()) ml =>
      ml = m ∧ i.toNat ≤ planes.length ∧
      ∀ (k : Nat) (hk : k < i.toNat) (hkL : k < planes.length),
        (planes[k]'hkL).Bounded ∧ evalPlaneInt wit.pt (planes[k]'hkL) < 0)
    (μ := fun (i, ()) => planes.length - i.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hk _ => False.elim (Nat.not_lt_zero _ hk)⟩
  rename_i ih hiLe hPre
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt : i.toNat < planes.length := hLen64 ▸ by assumption
      have hPlRo := minkpPlaneRoArr_at_bv hArr i hiLt
      let curPl := planes[i.toNat]'hiLt
      apply wp_call_of_spec; apply hSup; dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
      refine ⟨curPl, hPlRo, fun hBv hOkSup hFailSup => ?_⟩
      sym =>
      fsteps_nogrp
      · ftactic =>
          exact hFail6 fun h =>
            minkp_sup_le0_implies_not_bnd (by decide) (bv64_sle0_mp (by assumption)) hOkSup
              (h.2.2.2 i.toNat hiLt).1
      ftactic =>
      have hCurBnd : curPl.Bounded :=
        (minkp_sup_gt0_implies_bnd (bv64_sgt0_mp (by assumption)) hFailSup).1
      have hEvB := evalPlaneInt_in_i64 hPtBnd hCurBnd
      have hEvR : minkpInI64Range (evalPlaneInt wit.pt curPl) :=
        ⟨hEvB.2.2.2.2.2.2.2.2.2.2.2.2.1, hEvB.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      have hValEq : BitVec.ofInt 64 curPl.a * BitVec.ofInt 64 wit.x +
          BitVec.ofInt 64 curPl.b * BitVec.ofInt 64 wit.y +
          BitVec.ofInt 64 curPl.c * BitVec.ofInt 64 wit.z +
          BitVec.ofInt 64 curPl.d = BitVec.ofInt 64 (evalPlaneInt wit.pt curPl) := by
        rw [bv64_ofInt_mul_mp, bv64_ofInt_mul_mp, bv64_ofInt_mul_mp,
            bv64_ofInt_add_mp, bv64_ofInt_add_mp, bv64_ofInt_add_mp]; rfl
      rcases hPlRo with ⟨_, _, _, _, la, lb, lc, ld⟩
      sym =>
      fsteps_nogrp; ftactic => apply wp_load64_mp la
      fsteps_nogrp; ftactic => apply wp_load64_mp lb
      fsteps_nogrp; ftactic => apply wp_load64_mp lc
      fsteps_nogrp; ftactic => apply wp_load64_mp ld
      fsteps_nogrp
      · ftactic =>
          have hT : (0 : BitVec 64).sle (BitVec.ofInt 64 (evalPlaneInt wit.pt curPl)) = true := by
            rw [← hValEq]; assumption
          have hGe0 := bv64_ofInt_toInt_mp hEvR ▸ bv64_sle_true_iff_mp.mp hT
          exact hFail6 fun h => Int.not_lt.mpr hGe0 (h.2.2.2 i.toNat hiLt).2
      · ftactic => exact loop_measure_dec hiLt hLenLt64
      ftactic =>
      have hF : (0 : BitVec 64).sle (BitVec.ofInt 64 (evalPlaneInt wit.pt curPl)) = false := by
        rw [← hValEq]; assumption
      have hLt0 := bv64_ofInt_toInt_mp hEvR ▸ bv64_sle_false_iff_mp.mp hF
      exact ⟨rfl, loop_inv_step hiLt hLenLt64 hPre ⟨hCurBnd, hLt0⟩⟩
  ftactic =>
  have hiEnd := loop_exit_eq hiLe hLen64 (by assumption)
  exact hOkRet ⟨hLenPos, hLenMax, hPtBnd, fun k hk => hPre k (hiEnd ▸ hk) hk⟩

/-! ## 6. `brep_minkp_build_hspace_bsp_wp` (`5`) -/

private theorem minkp_internals_take_succ (planes : List Plane3D) {i : Nat}
    (hi : i < planes.length) :
    let internals := (List.range planes.length).map fun k =>
      minkpInternalNode (planes.getD k default) (k + 1) (planes.length + 1)
    internals.take (i + 1) =
      internals.take i ++ [minkpInternalNode (planes[i]'hi) (i + 1) (planes.length + 1)] := by
  dsimp only
  rw [List.take_succ_eq_append_getElem (by rw [List.length_map, List.length_range]; exact hi)]
  simp [List.getD_eq_getElem?_getD, hi]

public theorem brep_minkp_build_hspace_bsp_wp (Γ : Env)
    (hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec) :
    ∀ xs m Q X, brepMinkpBuildHspaceBspSpec xs m Q X →
      Func.wp Γ brep_minkp_build_hspace_bsp.body xs m Q X := by
  dsimp only [brep_minkp_build_hspace_bsp]
  rintro ⟨planesPtr, nBv, outPtr, ⟨⟩⟩ m Q X ⟨planes, dstPtr, cap, count0, pad, R,
    rfl, hCap57, hm0, hRro, hQ⟩
  have hArr0 := minkpPlaneRoArrayAt_frame
    (fperm% hm0 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆ MinkpNodeSlots dstPtr cap) ⋆ R) m)
      hRro
  have hLenLt64 := roArr_len_lt64 hArr0
  have hLen64 := bv64_ofNat_toNat_mp hLenLt64
  let P := (0 < planes.length ∧ planes.length ≤ minkpMaxPlanes ∧
    ∀ (i : Nat) (hi : i < planes.length), (planes[i]'hi).Bounded) ∧ planes.length + 2 ≤ cap
  have hFail6 : ¬ P → Q (6#64, ()) m :=
    fun hN => hQ 6#64 m (Or.inr (Or.inr rfl)) (fail6_iff_mp hN) (fun h => absurd h (by decide))
      (fun _ => rfl)
  have hFail5 : ¬ P → Q (5#64, ()) m :=
    fun hN => hQ 5#64 m (Or.inr (Or.inl rfl)) (fail5_iff_mp hN) (fun h => absurd h (by decide))
      (fun _ => rfl)
  have hOkRet : ∀ m', P → (MinkpBufAt outPtr dstPtr cap (planes.length + 2) pad ⋆
      MinkpNodeArrayAt dstPtr (minkpBuildHspaceNodes planes) ⋆
      MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * (planes.length + 2)))
        (cap - (planes.length + 2)) ⋆ R) m' → Q (1#64, ()) m' :=
    fun m' hP hm' => hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩ (fun _ => hm')
      (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_minkp_build_hspace_bsp_body]
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail6 fun ⟨h, _⟩ => ofNat64_eq0_fail hLen64 (by assumption) h.1
  · ftactic => exact hFail6 fun ⟨h, _⟩ => Nat.not_lt.mpr h.2.1 (hLen64 ▸ by assumption)
  ftactic =>
  have hLenPos : 0 < planes.length := ofNat64_pos_of_ne0 (by assumption)
  have hLenMax : planes.length ≤ minkpMaxPlanes := Nat.le_of_not_lt (hLen64 ▸ by assumption)
  floop_inv
    (inv := fun (k, ()) ml =>
      ml = m ∧ k.toNat ≤ planes.length ∧
      ∀ (j : Nat) (hj : j < k.toNat) (hjL : j < planes.length), (planes[j]'hjL).Bounded)
    (μ := fun (k, ()) => planes.length - k.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hj _ => False.elim (Nat.not_lt_zero _ hj)⟩
  rename_i ih hkLe hPre
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hkLt : k.toNat < planes.length := hLen64 ▸ by assumption
      have hPlRo := minkpPlaneRoArr_at_bv hArr0 k hkLt
      let curPl := planes[k.toNat]'hkLt
      apply wp_call_of_spec; apply hSup; dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
      refine ⟨curPl, hPlRo, fun hBv hOkSup hFailSup => ?_⟩
      sym =>
      fsteps_nogrp
      · ftactic =>
          exact hFail6 fun ⟨h, _⟩ =>
            minkp_sup_le0_implies_not_bnd (by decide) (bv64_sle0_mp (by assumption)) hOkSup
              (h.2.2 k.toNat hkLt)
      · ftactic => exact loop_measure_dec hkLt hLenLt64
      ftactic =>
      have hCurBnd : curPl.Bounded :=
        (minkp_sup_gt0_implies_bnd (bv64_sgt0_mp (by assumption)) hFailSup).1
      exact ⟨rfl, loop_inv_step hkLt hLenLt64 hPre hCurBnd⟩
  ftactic =>
  have hkEnd := loop_exit_eq hkLe hLen64 (by assumption)
  have hAllBnd : ∀ (j : Nat) (hj : j < planes.length), (planes[j]'hj).Bounded :=
    fun j hj => hPre j (hkEnd ▸ hj) hj
  obtain ⟨hCap64, _, _, lDst, lCap⟩ :=
    minkpBufAt_loads (fperm% hm0 : (MinkpBufAt outPtr dstPtr cap count0 pad ⋆ _) m)
  have hOutLeafToN : (BitVec.ofNat 64 planes.length + (1 : BitVec 64)).toNat = planes.length + 1 :=
    bv64_add_small_toNat hLenMax (c := 1) (by decide)
  have hCpEq : BitVec.ofNat 64 planes.length + (1 : BitVec 64) =
      BitVec.ofNat 64 (planes.length + 1) := bv64_add_small_eq hLenMax (c := 1) (by decide)
  have hTotEq : BitVec.ofNat 64 planes.length + (2 : BitVec 64) =
      BitVec.ofNat 64 (planes.length + 2) := bv64_add_small_eq hLenMax (c := 2) (by decide)
  have hN1Lt64 : planes.length + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hLenMax 1) (by decide)
  have hN2Lt64 : planes.length + 2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hLenMax 2) (by decide)
  sym =>
  fsteps_nogrp; ftactic => dsimp only; apply wp_load64_mp lDst
  fsteps_nogrp; ftactic => dsimp only; apply wp_load64_mp lCap
  fsteps_nogrp
  · ftactic => exact hFail5 fun ⟨_, hc⟩ => cap_ult_fail hCap64 hN2Lt64 (by assumption) hc
  ftactic =>
  have hCapOk : planes.length + 2 ≤ cap := cap_ult_ok hCap64 hN2Lt64 (by assumption)
  let internals := (List.range planes.length).map fun idx =>
    minkpInternalNode (planes.getD idx default) (idx + 1) (planes.length + 1)
  have hIntLen : internals.length = planes.length := by simp [internals]
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ planes.length ∧
      (MinkpBufAt outPtr dstPtr cap count0 pad ⋆
       MinkpNodeArrayAt dstPtr (internals.take i.toNat) ⋆
       MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat)) (cap - i.toNat) ⋆ R) ml)
    (μ := fun (i, ()) => planes.length - i.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, MinkpNodeArrayAt,
      Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    fperm hm0
  rename_i ml2 ih2 hiLe2 hInv2
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt : i.toNat < planes.length := hLen64 ▸ by assumption
      have hi1Lt64 : i.toNat + 1 < 2 ^ 64 := Nat.lt_trans (Nat.succ_lt_succ hiLt) hN1Lt64
      have hi1Nat := bv64_add1_toNat_mp hi1Lt64
      have hArrCur := minkpPlaneRoArrayAt_frame
        (fperm% hInv2 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆
          MinkpNodeArrayAt dstPtr (internals.take i.toNat) ⋆
          MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat)) (cap - i.toNat)) ⋆ R) ml2) hRro
      have hPlRo := minkpPlaneRoArr_at_bv hArrCur i hiLt
      rcases hPlRo with ⟨haR, hbR, hcR, hdR, la, lb, lc, ld⟩
      let nd := minkpInternalNode (planes[i.toNat]'hiLt) (i.toNat + 1) (planes.length + 1)
      have hTakeLen : (internals.take i.toNat).length = i.toNat :=
        List.length_take_of_le (hIntLen.symm ▸ Nat.le_of_lt hiLt)
      have hStep := minkpNodeSlots_append_one (base := dstPtr) (xs := internals.take i.toNat)
        (rem := cap - i.toNat) (cap_sub_pos_of_lt hiLt hCapOk) nd haR hbR hcR hdR
        (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide) hi1Lt64 hN1Lt64
        (by rw [hTakeLen]; fperm hInv2)
      rw [hTakeLen, ← bv64_mul64_mp dstPtr i] at hStep
      obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hNext⟩ := hStep
      have hCnEq : i + (1 : BitVec 64) = BitVec.ofNat 64 (i.toNat + 1) :=
        BitVec.eq_of_toNat_eq (by rw [hi1Nat, bv64_ofNat_toNat_mp hi1Lt64])
      sym =>
      ftactic => apply wp_load64_mp la
      fsteps_nogrp; ftactic => apply wp_load64_mp lb
      fsteps_nogrp; ftactic => apply wp_load64_mp lc
      fsteps_nogrp; ftactic => apply wp_load64_mp ld
      fsteps_nogrp; ftactic => apply wp_store64_mp ok0
      fsteps_nogrp; ftactic => apply wp_store64_mp ok1
      fsteps_nogrp; ftactic => apply wp_store64_mp ok2
      fsteps_nogrp; ftactic => apply wp_store64_mp ok3
      fsteps_nogrp; ftactic => apply wp_store64_mp ok4
      fsteps_nogrp; ftactic => apply wp_store64_mp ok5
      fsteps_nogrp; ftactic => rw [hCnEq]; apply wp_store64_mp ok6
      fsteps_nogrp; ftactic => rw [hCpEq]; apply wp_store64_mp ok7
      fsteps_nogrp
      · ftactic => exact loop_measure_dec hiLt hLenLt64
      ftactic =>
      rw [hi1Nat]
      refine ⟨Nat.succ_le_of_lt hiLt, ?_⟩
      rw [minkp_internals_take_succ planes hiLt, ← Nat.sub_sub]
      rw [show BitVec.ofNat 64 nd.childPos = BitVec.ofNat 64 (planes.length + 1) from rfl] at hNext
      fperm hNext
  ftactic =>
  have hiEnd := loop_exit_eq hiLe2 hLen64 (by assumption)
  rw [hiEnd, show internals.take planes.length = internals by rw [← hIntLen, List.take_length]]
    at hInv2
  have hStepIn := minkpNodeSlots_append_leafIn (base := dstPtr) (xs := internals)
    (rem := cap - planes.length) (cap_sub_n_pos hCapOk) (by rw [hIntLen]; fperm hInv2)
  rw [hIntLen] at hStepIn
  have hPtrN : dstPtr + BitVec.ofNat 64 planes.length * (64 : BitVec 64) =
      dstPtr + BitVec.ofNat 64 (64 * planes.length) := by rw [bv64_mul64_mp, hLen64]
  rw [← hPtrN] at hStepIn
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hmIn⟩ := hStepIn
  have hInLen : (internals ++ [minkpLeafIn]).length = planes.length + 1 := by simp [hIntLen]
  have hStepOut := minkpNodeSlots_append_leafOut (base := dstPtr) (xs := internals ++ [minkpLeafIn])
    (rem := cap - planes.length - 1) (cap_sub_n1_pos hCapOk) (by rw [hInLen]; fperm hmIn)
  rw [hInLen] at hStepOut
  have hPtrN1 : dstPtr + (BitVec.ofNat 64 planes.length + (1 : BitVec 64)) * (64 : BitVec 64) =
      dstPtr + BitVec.ofNat 64 (64 * (planes.length + 1)) := by rw [bv64_mul64_mp, hOutLeafToN]
  rw [← hPtrN1] at hStepOut
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hmOut⟩ := hStepOut
  obtain ⟨okCnt, hmFin⟩ :=
    minkpBufAt_store_count_rhs (planes.length + 2) (Nat.lt_of_le_of_lt hCapOk hCap64) hmOut
  sym =>
  ftactic => apply wp_store64_mp ok0
  fsteps_nogrp; ftactic => apply wp_store64_mp ok1
  fsteps_nogrp; ftactic => apply wp_store64_mp ok2
  fsteps_nogrp; ftactic => apply wp_store64_mp ok3
  fsteps_nogrp; ftactic => apply wp_store64_mp ok4
  fsteps_nogrp; ftactic => apply wp_store64_mp ok5
  fsteps_nogrp; ftactic => apply wp_store64_mp ok6
  fsteps_nogrp; ftactic => apply wp_store64_mp ok7
  fsteps_nogrp; ftactic => apply wp_store64_mp p0
  fsteps_nogrp; ftactic => apply wp_store64_mp p1
  fsteps_nogrp; ftactic => apply wp_store64_mp p2
  fsteps_nogrp; ftactic => apply wp_store64_mp p3
  fsteps_nogrp; ftactic => apply wp_store64_mp p4
  fsteps_nogrp; ftactic => apply wp_store64_mp p5
  fsteps_nogrp; ftactic => apply wp_store64_mp p6
  fsteps_nogrp; ftactic => apply wp_store64_mp p7
  fsteps_nogrp; ftactic => rw [hTotEq]; apply wp_store64_mp okCnt
  fsteps_nogrp; ftactic =>
  apply hOkRet _ ⟨⟨hLenPos, hLenMax, hAllBnd⟩, hCapOk⟩
  have hBuildEq : (internals ++ [minkpLeafIn]) ++ [minkpLeafOut] =
      minkpBuildHspaceNodes planes := by simp [internals, minkpBuildHspaceNodes]
  rw [hBuildEq, Nat.sub_sub, Nat.sub_sub, Nat.add_assoc] at hmFin
  fperm hmFin

/-! ## 7. `brep_minkp_produce_erode_bsp_wp` (`6`) -/

private theorem minkp_erode_internals_take_succ (planes : List Plane3D) (r : Int)
    (mk om : Nat) {i : Nat} (hi : i < planes.length) :
    let eroded := minkpMaskedPlanes planes r mk 0 om
    let internals := (List.range eroded.length).map fun k =>
      minkpInternalNode (eroded.getD k default) (k + 1) (eroded.length + 1)
    internals.take (i + 1) =
      internals.take i ++
        [minkpInternalNode (minkpMaskedPlane (planes[i]'hi) r mk 0 om i) (i + 1)
          (planes.length + 1)] := by
  dsimp only
  have hEL : (minkpMaskedPlanes planes r mk 0 om).length = planes.length := by
    unfold minkpMaskedPlanes; simp
  rw [List.take_succ_eq_append_getElem (by rw [List.length_map, List.length_range, hEL]; exact hi)]
  simp [minkpMaskedPlanes, List.getD_eq_getElem?_getD, hi]

public theorem brep_minkp_produce_erode_bsp_wp (Γ : Env)
    (hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec)
    (hChk : Γ.Has "brep_minkp_check_offset_planes" brepMinkpCheckOffsetPlanesSpec) :
    ∀ xs m Q X, brepMinkpProduceErodeBspSpec xs m Q X →
      Func.wp Γ brep_minkp_produce_erode_bsp.body xs m Q X := by
  dsimp only [brep_minkp_produce_erode_bsp]
  rintro ⟨planesPtr, nBv, rBv, mkBv, omBv, outPtr, ⟨⟩⟩ m Q X ⟨planes, dstPtr, cap, count0, pad, R,
    rfl, hCap57, hm0, hRro, hQ⟩
  have hArr0 := minkpPlaneRoArrayAt_frame
    (fperm% hm0 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆ MinkpNodeSlots dstPtr cap) ⋆ R) m)
      hRro
  have hLenLt64 := roArr_len_lt64 hArr0
  have hLen64 := bv64_ofNat_toNat_mp hLenLt64
  let eroded := minkpMaskedPlanes planes rBv.toInt mkBv.toNat 0 omBv.toNat
  let P := minkpOffsetPlanesOk planes rBv.toInt mkBv.toNat 0 omBv.toNat ∧ planes.length + 2 ≤ cap
  have hFail6 : ¬ P → Q (6#64, ()) m :=
    fun hN => hQ 6#64 m (Or.inr (Or.inr rfl)) (fail6_iff_mp hN) (fun h => absurd h (by decide))
      (fun _ => rfl)
  have hFail5 : ¬ P → Q (5#64, ()) m :=
    fun hN => hQ 5#64 m (Or.inr (Or.inl rfl)) (fail5_iff_mp hN) (fun h => absurd h (by decide))
      (fun _ => rfl)
  have hOkRet : ∀ m', P → (MinkpBufAt outPtr dstPtr cap (planes.length + 2) pad ⋆
      MinkpNodeArrayAt dstPtr (minkpBuildHspaceNodes eroded) ⋆
      MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * (planes.length + 2)))
        (cap - (planes.length + 2)) ⋆ R) m' → Q (1#64, ()) m' :=
    fun m' hP hm' => hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩ (fun _ => hm')
      (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_minkp_produce_erode_bsp_body]
  apply wp_call_of_spec; apply hChk; dsimp only [vals, Arg.val, brepMinkpCheckOffsetPlanesSpec]
  refine ⟨planes, rfl, hArr0, fun rcChk _ hIffChk => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail6 fun ⟨h, _⟩ => (by assumption : rcChk ≠ 1#64) (hIffChk.mpr h)
  ftactic =>
  have hOk : minkpOffsetPlanesOk planes rBv.toInt mkBv.toNat 0 omBv.toNat :=
    hIffChk.mp (by assumption)
  have hLenMax := hOk.2.1; have hMkLe := hOk.2.2.2.1
  obtain ⟨hCap64, _, _, lDst, lCap⟩ :=
    minkpBufAt_loads (fperm% hm0 : (MinkpBufAt outPtr dstPtr cap count0 pad ⋆ _) m)
  have hOutLeafToN : (BitVec.ofNat 64 planes.length + (1 : BitVec 64)).toNat = planes.length + 1 :=
    bv64_add_small_toNat hLenMax (c := 1) (by decide)
  have hCpEq : BitVec.ofNat 64 planes.length + (1 : BitVec 64) =
      BitVec.ofNat 64 (planes.length + 1) := bv64_add_small_eq hLenMax (c := 1) (by decide)
  have hTotEq : BitVec.ofNat 64 planes.length + (2 : BitVec 64) =
      BitVec.ofNat 64 (planes.length + 2) := bv64_add_small_eq hLenMax (c := 2) (by decide)
  have hN1Lt64 : planes.length + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hLenMax 1) (by decide)
  have hN2Lt64 : planes.length + 2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hLenMax 2) (by decide)
  sym =>
  fsteps_nogrp; ftactic => dsimp only; apply wp_load64_mp lDst
  fsteps_nogrp; ftactic => dsimp only; apply wp_load64_mp lCap
  fsteps_nogrp
  · ftactic => exact hFail5 fun ⟨_, hc⟩ => cap_ult_fail hCap64 hN2Lt64 (by assumption) hc
  ftactic =>
  have hCapOk : planes.length + 2 ≤ cap := cap_ult_ok hCap64 hN2Lt64 (by assumption)
  have hELen : eroded.length = planes.length := by
    dsimp only [eroded]; unfold minkpMaskedPlanes; simp
  let internals := (List.range eroded.length).map fun idx =>
    minkpInternalNode (eroded.getD idx default) (idx + 1) (eroded.length + 1)
  have hIntLen : internals.length = planes.length := by simp [internals, hELen]
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ planes.length ∧
      (MinkpBufAt outPtr dstPtr cap count0 pad ⋆
       MinkpNodeArrayAt dstPtr (internals.take i.toNat) ⋆
       MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat)) (cap - i.toNat) ⋆ R) ml)
    (μ := fun (i, ()) => planes.length - i.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, MinkpNodeArrayAt,
      Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    fperm hm0
  rename_i ml2 ih2 hiLe2 hInv2
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt : i.toNat < planes.length := hLen64 ▸ by assumption
      have hi1Lt64 : i.toNat + 1 < 2 ^ 64 := Nat.lt_trans (Nat.succ_lt_succ hiLt) hN1Lt64
      have hi1Nat := bv64_add1_toNat_mp hi1Lt64
      have hArrCur := minkpPlaneRoArrayAt_frame
        (fperm% hInv2 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆
          MinkpNodeArrayAt dstPtr (internals.take i.toNat) ⋆
          MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat)) (cap - i.toNat)) ⋆ R) ml2) hRro
      have hPlRo := minkpPlaneRoArr_at_bv hArrCur i hiLt
      have ⟨haR, hbR, hcR, _, la, lb, lc, ld⟩ := hPlRo
      let curPl := planes[i.toNat]'hiLt
      let effPl := minkpMaskedPlane curPl rBv.toInt mkBv.toNat 0 omBv.toNat i.toNat
      have hCurBnd := (hOk.2.2.2.2.2 i.toNat hiLt).1
      have hEffDR : minkpInI64Range effPl.d := planeD_inRange (hOk.2.2.2.2.2 i.toNat hiLt).2
      let nd := minkpInternalNode effPl (i.toNat + 1) (planes.length + 1)
      have hTakeLen : (internals.take i.toNat).length = i.toNat :=
        List.length_take_of_le (hIntLen.symm ▸ Nat.le_of_lt hiLt)
      have hNdA : nd.a = curPl.a := by
        dsimp only [nd, effPl, minkpInternalNode, minkpMaskedPlane, minkpOffsetPlane]; split <;> rfl
      have hNdB : nd.b = curPl.b := by
        dsimp only [nd, effPl, minkpInternalNode, minkpMaskedPlane, minkpOffsetPlane]; split <;> rfl
      have hNdC : nd.c = curPl.c := by
        dsimp only [nd, effPl, minkpInternalNode, minkpMaskedPlane, minkpOffsetPlane]; split <;> rfl
      have hStep := minkpNodeSlots_append_one (base := dstPtr) (xs := internals.take i.toNat)
        (rem := cap - i.toNat) (cap_sub_pos_of_lt hiLt hCapOk) nd
        (hNdA ▸ haR) (hNdB ▸ hbR) (hNdC ▸ hcR) hEffDR
        (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide) hi1Lt64 hN1Lt64
        (by rw [hTakeLen]; fperm hInv2)
      rw [hTakeLen, ← bv64_mul64_mp dstPtr i] at hStep
      obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hNext⟩ := hStep
      have hCnEq : i + (1 : BitVec 64) = BitVec.ofNat 64 (i.toNat + 1) :=
        BitVec.eq_of_toNat_eq (by rw [hi1Nat, bv64_ofNat_toNat_mp hi1Lt64])
      sym =>
      ftactic => apply wp_load64_mp la
      fsteps_nogrp; ftactic => apply wp_load64_mp lb
      fsteps_nogrp; ftactic => apply wp_load64_mp lc
      fsteps_nogrp; ftactic => apply wp_load64_mp ld
      fsteps_nogrp; ftactic =>
      apply wp_join_group (ts := [i64])
        (P := fun (ov, ()) m1 =>
          ml2 = m1 ∧
            ov = if minkpIsOpenFace omBv.toNat i.toNat then (1 : BitVec 64) else (0 : BitVec 64))
      · rintro _Jo ⟨ov, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        sym =>
        fsteps_nogrp; ftactic =>
        apply wp_join_group (ts := [i64])
          (P := fun (dv, ()) m2 => ml2 = m2 ∧ dv = BitVec.ofInt 64 effPl.d)
        · rintro _Jd ⟨dEffV, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
          simp only [hNdA, hNdB, hNdC] at ok1 ok2 ok3 ok4 ok5 ok6 ok7 hNext
          sym =>
          fsteps_nogrp; ftactic => apply wp_store64_mp ok0
          fsteps_nogrp; ftactic => apply wp_store64_mp ok1
          fsteps_nogrp; ftactic => apply wp_store64_mp ok2
          fsteps_nogrp; ftactic => apply wp_store64_mp ok3
          fsteps_nogrp; ftactic => apply wp_store64_mp ok4
          fsteps_nogrp; ftactic => apply wp_store64_mp ok5
          fsteps_nogrp; ftactic => rw [hCnEq]; apply wp_store64_mp ok6
          fsteps_nogrp; ftactic => rw [hCpEq]; apply wp_store64_mp ok7
          fsteps_nogrp
          · ftactic => exact loop_measure_dec hiLt hLenLt64
          ftactic =>
          rw [hi1Nat]
          refine ⟨Nat.succ_le_of_lt hiLt, ?_⟩
          rw [minkp_erode_internals_take_succ planes rBv.toInt mkBv.toNat omBv.toNat hiLt,
              ← Nat.sub_sub]
          rw [show BitVec.ofNat 64 nd.childPos =
            BitVec.ofNat 64 (planes.length + 1) from rfl] at hNext
          fperm hNext
        · intro Jd hJd
          sym =>
          fsteps_nogrp
          · ftactic =>
              have hClosed : minkpIsOpenFace omBv.toNat i.toNat = false :=
                minkp_open_false_of_ite_eq0 (by assumption)
              apply wp_call_of_spec; apply hSup
              dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
              refine ⟨curPl, hPlRo, fun hBv hOkSup _ => ?_⟩
              have hEqH := hOkSup ⟨hCurBnd, hMkLe⟩
              sym =>
              fsteps; ftactic =>
              refine ⟨rfl, ?_⟩
              rw [hEqH, ← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_mul_mp, bv64_ofInt_add_mp]
              dsimp only [effPl]; unfold minkpMaskedPlane minkpOffsetPlane; simp [hClosed]; rfl
          · ftactic =>
              have hOpen : minkpIsOpenFace omBv.toNat i.toNat = true :=
                minkp_open_true_of_ite_ne0 (by assumption)
              sym =>
              fsteps; ftactic =>
              refine ⟨rfl, ?_⟩; dsimp only [effPl]; unfold minkpMaskedPlane; simp [hOpen]; rfl
      · intro Jo hJo
        sym =>
        fsteps
        · ftactic => exact ⟨rfl, bv64_open_mask_bit_mp omBv i (by assumption)⟩
        · ftactic =>
            refine ⟨rfl, ?_⟩; unfold minkpIsOpenFace
            simp [show ¬ i.toNat < 64 from by assumption]
  ftactic =>
  have hiEnd := loop_exit_eq hiLe2 hLen64 (by assumption)
  rw [hiEnd, show internals.take planes.length = internals by rw [← hIntLen, List.take_length]]
    at hInv2
  have hStepIn := minkpNodeSlots_append_leafIn (base := dstPtr) (xs := internals)
    (rem := cap - planes.length) (cap_sub_n_pos hCapOk) (by rw [hIntLen]; fperm hInv2)
  rw [hIntLen] at hStepIn
  have hPtrN : dstPtr + BitVec.ofNat 64 planes.length * (64 : BitVec 64) =
      dstPtr + BitVec.ofNat 64 (64 * planes.length) := by rw [bv64_mul64_mp, hLen64]
  rw [← hPtrN] at hStepIn
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hmIn⟩ := hStepIn
  have hInLen : (internals ++ [minkpLeafIn]).length = planes.length + 1 := by simp [hIntLen]
  have hStepOut := minkpNodeSlots_append_leafOut (base := dstPtr) (xs := internals ++ [minkpLeafIn])
    (rem := cap - planes.length - 1) (cap_sub_n1_pos hCapOk) (by rw [hInLen]; fperm hmIn)
  rw [hInLen] at hStepOut
  have hPtrN1 : dstPtr + (BitVec.ofNat 64 planes.length + (1 : BitVec 64)) * (64 : BitVec 64) =
      dstPtr + BitVec.ofNat 64 (64 * (planes.length + 1)) := by rw [bv64_mul64_mp, hOutLeafToN]
  rw [← hPtrN1] at hStepOut
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hmOut⟩ := hStepOut
  obtain ⟨okCnt, hmFin⟩ :=
    minkpBufAt_store_count_rhs (planes.length + 2) (Nat.lt_of_le_of_lt hCapOk hCap64) hmOut
  sym =>
  ftactic => apply wp_store64_mp ok0
  fsteps_nogrp; ftactic => apply wp_store64_mp ok1
  fsteps_nogrp; ftactic => apply wp_store64_mp ok2
  fsteps_nogrp; ftactic => apply wp_store64_mp ok3
  fsteps_nogrp; ftactic => apply wp_store64_mp ok4
  fsteps_nogrp; ftactic => apply wp_store64_mp ok5
  fsteps_nogrp; ftactic => apply wp_store64_mp ok6
  fsteps_nogrp; ftactic => apply wp_store64_mp ok7
  fsteps_nogrp; ftactic => apply wp_store64_mp p0
  fsteps_nogrp; ftactic => apply wp_store64_mp p1
  fsteps_nogrp; ftactic => apply wp_store64_mp p2
  fsteps_nogrp; ftactic => apply wp_store64_mp p3
  fsteps_nogrp; ftactic => apply wp_store64_mp p4
  fsteps_nogrp; ftactic => apply wp_store64_mp p5
  fsteps_nogrp; ftactic => apply wp_store64_mp p6
  fsteps_nogrp; ftactic => apply wp_store64_mp p7
  fsteps_nogrp; ftactic => rw [hTotEq]; apply wp_store64_mp okCnt
  fsteps_nogrp; ftactic =>
  apply hOkRet _ ⟨hOk, hCapOk⟩
  have hBuildEq : (internals ++ [minkpLeafIn]) ++ [minkpLeafOut] =
      minkpBuildHspaceNodes eroded := by simp [internals, minkpBuildHspaceNodes]
  rw [hBuildEq, Nat.sub_sub, Nat.sub_sub, Nat.add_assoc] at hmFin
  fperm hmFin

/-! ## 8. `brep_minkp_check_axis_dilate_wp` & `brep_minkp_write_axis_slab_wp` -/

private theorem bv64_sub_coord_toNat_mp (x y : BitVec 64) :
    (2 ^ 64 - y.toNat + x.toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 =
      ((BitVec.ofInt 64 (x.toInt - y.toInt)).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 :=
        by
  have hxy : x - y = BitVec.ofInt 64 (x.toInt - y.toInt) := by
    rw [← bv64_ofInt_sub_mp, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  have h1 : (x - y + (262144 : BitVec 64)).toNat =
      ((BitVec.ofInt 64 (x.toInt - y.toInt)).toNat +
        BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 := by
    rw [hxy, BitVec.toNat_add]
  rw [← h1, BitVec.toNat_add, BitVec.toNat_sub, Nat.mod_add_mod]

private theorem bv64_add_coord_toNat_mp (x y : BitVec 64) :
    (x.toNat + y.toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 =
      ((BitVec.ofInt 64 (x.toInt + y.toInt)).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 :=
        by
  have hxy : x + y = BitVec.ofInt 64 (x.toInt + y.toInt) := by
    rw [← bv64_ofInt_add_mp, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  have h1 : (x + y + (262144 : BitVec 64)).toNat =
      ((BitVec.ofInt 64 (x.toInt + y.toInt)).toNat +
        BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 := by
    rw [hxy, BitVec.toNat_add]
  rw [← h1, BitVec.toNat_add, BitVec.toNat_add, Nat.mod_add_mod]

public theorem brep_minkp_check_axis_dilate_wp (Γ : Env) :
    ∀ xs m Q X, brepMinkpCheckAxisDilateSpec xs m Q X →
      Func.wp Γ brep_minkp_check_axis_dilate.body xs m Q X := by
  dsimp only [brep_minkp_check_axis_dilate]
  rintro ⟨loBv, hiBv, rBv, ⟨⟩⟩ m Q X ⟨hrOk, hQ⟩
  let P := -bsp3dCoordBound ≤ loBv.toInt ∧ loBv.toInt ≤ bsp3dCoordBound ∧
    -bsp3dCoordBound ≤ hiBv.toInt ∧ hiBv.toInt ≤ bsp3dCoordBound ∧ loBv.toInt < hiBv.toInt ∧
    -bsp3dCoordBound ≤ loBv.toInt - rBv.toInt ∧ loBv.toInt - rBv.toInt ≤ bsp3dCoordBound ∧
    -bsp3dCoordBound ≤ hiBv.toInt + rBv.toInt ∧ hiBv.toInt + rBv.toInt ≤ bsp3dCoordBound
  have hFail6 : ¬ P → Q (6#64, ()) m := fun hN => hQ 6#64 (Or.inr rfl) (fail6_iff_mp hN)
  have hOkRet : P → Q (1#64, ()) m := fun hP => hQ 1#64 (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩
  clear hQ
  dsimp only [Func.wp, brep_minkp_check_axis_dilate_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply hFail6
        have hloEq : loBv.toNat = (BitVec.ofInt 64 loBv.toInt).toNat := by rw [BitVec.ofInt_toInt]
        have h := bv64_coord_fail_mp (bv64_toInt_inRange_mp loBv) (by rw [← hloEq]; assumption)
        exact fun hp => h ⟨hp.1, hp.2.1⟩
    · ftactic =>
        apply hFail6
        have hhiEq : hiBv.toNat = (BitVec.ofInt 64 hiBv.toInt).toNat := by rw [BitVec.ofInt_toInt]
        have h := bv64_coord_fail_mp (bv64_toInt_inRange_mp hiBv) (by rw [← hhiEq]; assumption)
        exact fun hp => h ⟨hp.2.2.1, hp.2.2.2.1⟩
    · ftactic =>
        apply hFail6
        have h := bv64_sle_true_iff_mp.mp (by assumption : hiBv.sle loBv = true)
        exact fun hp => Int.not_lt.mpr h hp.2.2.2.2.1
    · ftactic =>
        refine hFail6 fun hp => ?_
        have h := bv64_coord_fail_mp (coord_sub_inRange hp.1 hp.2.1 hrOk)
          (by rw [← bv64_sub_coord_toNat_mp]; assumption)
        exact h ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩
    · ftactic =>
        refine hFail6 fun hp => ?_
        have h := bv64_coord_fail_mp (coord_add_inRange hp.2.2.1 hp.2.2.2.1 hrOk)
          (by rw [← bv64_add_coord_toNat_mp]; assumption)
        exact h ⟨hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩
    · ftactic =>
        rename_i hlo hhi hcmp hdlo
        have hloEq : loBv.toNat = (BitVec.ofInt 64 loBv.toInt).toNat := by rw [BitVec.ofInt_toInt]
        have hhiEq : hiBv.toNat = (BitVec.ofInt 64 hiBv.toInt).toNat := by rw [BitVec.ofInt_toInt]
        rw [hloEq] at hlo; rw [hhiEq] at hhi; rw [bv64_sub_coord_toNat_mp] at hdlo
        have hloB := bv64_coord_ok_mp (bv64_toInt_inRange_mp loBv) hlo
        have hhiB := bv64_coord_ok_mp (bv64_toInt_inRange_mp hiBv) hhi
        have hlt : loBv.toInt < hiBv.toInt := bv64_sle_false_iff_mp.mp hcmp
        have hdloB := bv64_coord_ok_mp (coord_sub_inRange hloB.1 hloB.2 hrOk) hdlo
        have hdhiB := bv64_coord_ok_mp (coord_add_inRange hhiB.1 hhiB.2 hrOk)
          (by rw [← bv64_add_coord_toNat_mp]; assumption)
        exact hOkRet ⟨hloB.1, hloB.2, hhiB.1, hhiB.2, hlt, hdloB.1, hdloB.2, hdhiB.1, hdhiB.2⟩

public theorem brep_minkp_write_axis_slab_wp (Γ : Env) :
    ∀ xs m Q X, brepMinkpWriteAxisSlabSpec xs m Q X →
      Func.wp Γ brep_minkp_write_axis_slab.body xs m Q X := by
  dsimp only [brep_minkp_write_axis_slab]
  rintro ⟨dstPtr, idxBv, axisBv, loBv, hiBv, ⟨⟩⟩ m Q X
    ⟨R, hIdxLe, hAxLe, hLo1, hLo2, hHi1, hHi2, hm0, hQ⟩
  have hLoR : minkpInI64Range loBv.toInt := bv64_toInt_inRange_mp loBv
  have hNHiR : minkpInI64Range (-hiBv.toInt) := coord_neg_inRange hHi1 hHi2
  let na : Int := if axisBv.toNat == 0 then 1 else 0
  let nb : Int := if axisBv.toNat == 1 then 1 else 0
  let nc : Int := if axisBv.toNat == 2 then 1 else 0
  have hNaR : minkpInI64Range na := by dsimp only [na]; split <;> exact ⟨by decide, by decide⟩
  have hNbR : minkpInI64Range nb := by dsimp only [nb]; split <;> exact ⟨by decide, by decide⟩
  have hNcR : minkpInI64Range nc := by dsimp only [nc]; split <;> exact ⟨by decide, by decide⟩
  have hNNaR : minkpInI64Range (-na) := by dsimp only [na]; split <;> exact ⟨by decide, by decide⟩
  have hNNbR : minkpInI64Range (-nb) := by dsimp only [nb]; split <;> exact ⟨by decide, by decide⟩
  have hNNcR : minkpInI64Range (-nc) := by dsimp only [nc]; split <;> exact ⟨by decide, by decide⟩
  let n0 := minkpInternalNode ⟨-na, -nb, -nc, loBv.toInt⟩ (idxBv.toNat + 1) 7
  let n1 := minkpInternalNode ⟨na, nb, nc, -hiBv.toInt⟩ (idxBv.toNat + 2) 7
  dsimp only [Func.wp, brep_minkp_write_axis_slab_body]
  sym =>
    fsteps_nogrp; ftactic =>
      apply wp_join_group (ts := [i64, i64, i64])
        (P := fun (va, vb, vc, ()) m1 =>
          m = m1 ∧ va = BitVec.ofInt 64 na ∧ vb = BitVec.ofInt 64 nb ∧ vc = BitVec.ofInt 64 nc)
      · rintro _Jax ⟨va, vb, vc, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl, rfl⟩
        have hIdx1Lt64 : idxBv.toNat + 1 < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_right hIdxLe 1) (by decide)
        have hIdx2Lt64 : idxBv.toNat + 2 < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_right hIdxLe 2) (by decide)
        have hIdx1Eq : idxBv + (1 : BitVec 64) = BitVec.ofNat 64 (idxBv.toNat + 1) :=
          BitVec.eq_of_toNat_eq
            (by rw [bv64_add1_toNat_mp hIdx1Lt64, bv64_ofNat_toNat_mp hIdx1Lt64])
        have hIdx2Eq : BitVec.ofNat 64 (idxBv.toNat + 1) + (1 : BitVec 64) =
            BitVec.ofNat 64 (idxBv.toNat + 2) :=
          BitVec.eq_of_toNat_eq (by
            rw [bv64_add1_toNat_mp (by rw [bv64_ofNat_toNat_mp hIdx1Lt64]; exact hIdx2Lt64),
                bv64_ofNat_toNat_mp hIdx1Lt64, bv64_ofNat_toNat_mp hIdx2Lt64])
        let base := dstPtr + BitVec.ofNat 64 (64 * idxBv.toNat)
        have hPtr0 := bv64_mul64_mp dstPtr idxBv
        have hPtr1 : dstPtr + BitVec.ofNat 64 (idxBv.toNat + 1) * (64 : BitVec 64) =
            base + BitVec.ofNat 64 (64 * 1) := by
          dsimp only [base]
          rw [bv64_mul64_mp, bv64_ofNat_toNat_mp hIdx1Lt64, ← bv64_step64_right_mp,
              BitVec.add_assoc]
        have hS0 := minkpNodeSlots_append_one (base := base) (xs := []) (rem := 2) (by decide)
          n0 hNNaR hNNbR hNNcR hLoR (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)
          hIdx1Lt64 (show 7 < 2 ^ 64 by decide) (by simp [MinkpNodeArrayAt]; fperm hm0)
        simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, List.nil_append] at hS0
        obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, hm1⟩ := hS0
        have hS1 := minkpNodeSlots_append_one (base := base) (xs := [n0]) (rem := 1) (by decide)
          n1 hNaR hNbR hNcR hNHiR (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)
          hIdx2Lt64 (show 7 < 2 ^ 64 by decide) (by simp only [List.length_singleton]; fperm hm1)
        simp only [List.length_singleton, Nat.sub_self, MinkpNodeSlots] at hS1
        obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hm2⟩ := hS1
        sym =>
          fsteps_nogrp; ftactic =>
            have hSubH : (0 : BitVec 64) - hiBv = BitVec.ofInt 64 (-hiBv.toInt) := by
              rw [← bv64_zero_sub_ofInt_mp hiBv.toInt, BitVec.ofInt_toInt]
            sym =>
              ftactic => rw [bv64_zero_sub_ofInt_mp, hPtr0]; apply wp_store64_mp a0
              fsteps_nogrp; ftactic => rw [bv64_zero_sub_ofInt_mp, hPtr0]; apply wp_store64_mp a1
              fsteps_nogrp; ftactic => rw [bv64_zero_sub_ofInt_mp, hPtr0]; apply wp_store64_mp a2
              fsteps_nogrp; ftactic =>
                rw [(BitVec.ofInt_toInt (x := loBv)).symm, hPtr0]; apply wp_store64_mp a3
              fsteps_nogrp; ftactic => rw [hPtr0]; apply wp_store64_mp a4
              fsteps_nogrp; ftactic => rw [hPtr0]; apply wp_store64_mp a5
              fsteps_nogrp; ftactic => rw [hIdx1Eq, hPtr0]; apply wp_store64_mp a6
              fsteps_nogrp; ftactic => rw [hPtr0]; apply wp_store64_mp a7
              fsteps_nogrp; ftactic => rw [hPtr1]; apply wp_store64_mp b0
              fsteps_nogrp; ftactic => rw [hPtr1]; apply wp_store64_mp b1
              fsteps_nogrp; ftactic => rw [hPtr1]; apply wp_store64_mp b2
              fsteps_nogrp; ftactic => rw [hSubH, hPtr1]; apply wp_store64_mp b3
              fsteps_nogrp; ftactic => rw [hPtr1]; apply wp_store64_mp b4
              fsteps_nogrp; ftactic => rw [hPtr1]; apply wp_store64_mp b5
              fsteps_nogrp; ftactic => rw [hIdx2Eq, hPtr1]; apply wp_store64_mp b6
              fsteps_nogrp; ftactic => rw [hPtr1]; apply wp_store64_mp b7
              fsteps_nogrp; ftactic =>
                rw [show BitVec.ofNat 64 n1.childPos = (7 : BitVec 64) from rfl] at hm2
                fperm hm2
      · intro Jax hJax
        sym =>
          fsteps
          · ftactic =>
              have hA0 : axisBv.toNat = 0 := congrArg BitVec.toNat (by assumption : axisBv = 0)
              refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [na, nb, nc, hA0]
          · ftactic =>
              have hA1 : axisBv.toNat = 1 := congrArg BitVec.toNat (by assumption : axisBv = 1)
              refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [na, nb, nc, hA1]
          · ftactic =>
              have hA2 : axisBv.toNat = 2 :=
                bv64_toNat_eq2_of_ne01 hAxLe (by assumption) (by assumption)
              refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [na, nb, nc, hA2]

/-! ## 9. `#assert_std3` Guards (`100%` of Public Theorems) -/

#assert_std3 wp_load64_mp
#assert_std3 wp_store64_mp
#assert_std3 bv64_ofNat_toNat_mp
#assert_std3 bv64_add1_toNat_mp
#assert_std3 bv64_mul64_mp
#assert_std3 bv64_mul32_mp
#assert_std3 bv64_ofInt_toInt_mp
#assert_std3 bv64_toInt_inRange_mp
#assert_std3 bv64_ofInt_eq_iff_mp
#assert_std3 bv64_ofInt_eq_zero_iff_mp
#assert_std3 bv64_ofInt_slt_true_iff_mp
#assert_std3 bv64_ofInt_slt_false_iff_mp
#assert_std3 bv64_sle_true_iff_mp
#assert_std3 bv64_sle_false_iff_mp
#assert_std3 bv64_sle0_mp
#assert_std3 bv64_sgt0_mp
#assert_std3 bv64_slt_true_iff_mp
#assert_std3 bv64_slt_false_iff_mp
#assert_std3 bv64_ofInt_mul_mp
#assert_std3 bv64_ofInt_add_mp
#assert_std3 bv64_ofInt_sub_mp
#assert_std3 bv64_zero_sub_ofInt_mp
#assert_std3 bv64_coord_ok_mp
#assert_std3 bv64_coord_fail_mp
#assert_std3 bv64_planeD_ok_mp
#assert_std3 bv64_planeD_fail_mp
#assert_std3 bv64_or3_eq_zero_iff_mp
#assert_std3 bv64_open_mask_bit_mp
#assert_std3 fail6_iff_mp
#assert_std3 fail5_iff_mp
#assert_std3 array64_four_eq_mp
#assert_std3 array64_eight_eq_mp
#assert_std3 minkpPlaneRoArr_at_bv
#assert_std3 minkpVertRoArr_at_bv
#assert_std3 minkpPlaneRoAt_frame
#assert_std3 minkpPlaneRoArrayAt_frame
#assert_std3 minkpBoxRoAt_frame
#assert_std3 minkpPlaneSlot_store
#assert_std3 minkpNodeSlot_store
#assert_std3 minkpNodeArrayAt_append
#assert_std3 minkpNodeArrayAt_snoc
#assert_std3 minkpNodeSlots_split_head
#assert_std3 minkpNodeSlots_append_one
#assert_std3 minkpNodeSlots_append_leafIn
#assert_std3 minkpNodeSlots_append_leafOut
#assert_std3 minkpBufAt_loads
#assert_std3 minkpBufAt_store_count
#assert_std3 minkpBufAt_store_count_rhs
#assert_std3 minkp_intAbs_range
#assert_std3 minkp_sup_le0_implies_not_bnd
#assert_std3 minkp_sup_gt0_implies_bnd
#assert_std3 minkp_nonzero_of_or_ne
#assert_std3 minkp_not_nonzero_of_or_eq
#assert_std3 minkp_open_false_of_ite_eq0
#assert_std3 minkp_open_true_of_ite_ne0
#assert_std3 brep_minkp_support_norm_wp
#assert_std3 brep_minkp_offset_plane_linf_wp
#assert_std3 brep_minkp_check_offset_planes_wp
#assert_std3 brep_minkp_check_hspace_bounds_wp
#assert_std3 brep_minkp_build_hspace_bsp_wp
#assert_std3 brep_minkp_produce_erode_bsp_wp
#assert_std3 brep_minkp_check_axis_dilate_wp
#assert_std3 brep_minkp_write_axis_slab_wp

end LeanQbe.T.Examples.BRep.Proofs
