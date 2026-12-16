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
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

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
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.MinkowskiProd
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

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
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

public theorem bv64_mul32_mp (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

public theorem bv64_ofInt_toInt_mp {v : Int} (hv : minkpInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  unfold minkpInI64Range at hv; omega

public theorem bv64_toInt_inRange_mp (x : BitVec 64) : minkpInI64Range x.toInt := by
  unfold minkpInI64Range; have h1 := x.le_toInt; have h2 := x.toInt_lt; constructor <;> omega

private theorem bv64_ofInt_toNat_int_mp {v : Int} (hv : minkpInI64Range v) :
    ((BitVec.ofInt 64 v).toNat : Int) = if 0 ≤ v then v else v + 2 ^ 64 := by
  have h1 := bv64_ofInt_toInt_mp hv
  rw [BitVec.toInt_eq_toNat_cond] at h1
  have hlt := (BitVec.ofInt 64 v).isLt
  unfold minkpInI64Range at hv; split at h1 <;> split <;> omega

public theorem bv64_ofInt_eq_iff_mp {a b : Int}
    (ha : minkpInI64Range a) (hb : minkpInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b :=
  ⟨fun h => by have hi := congrArg BitVec.toInt h
               rwa [bv64_ofInt_toInt_mp ha, bv64_ofInt_toInt_mp hb] at hi,
   fun h => by subst h; rfl⟩

public theorem bv64_ofInt_eq_zero_iff_mp {v : Int} (hv : minkpInI64Range v) :
    BitVec.ofInt 64 v = 0#64 ↔ v = 0 := by
  have hz : (0#64 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  rw [hz]; exact bv64_ofInt_eq_iff_mp hv (by unfold minkpInI64Range; omega)

public theorem bv64_ofInt_slt_true_iff_mp {a b : Int}
    (ha : minkpInI64Range a) (hb : minkpInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, bv64_ofInt_toInt_mp ha, bv64_ofInt_toInt_mp hb]

public theorem bv64_ofInt_slt_false_iff_mp {a b : Int}
    (ha : minkpInI64Range a) (hb : minkpInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false ↔ b ≤ a := by
  have h := bv64_ofInt_slt_true_iff_mp ha hb
  cases hcmp : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b)
  · simp only [hcmp, Bool.false_eq_true, false_iff] at h
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hcmp, true_iff] at h
    exact ⟨fun hf => (by cases hf), fun hle => by omega⟩

public theorem bv64_sle_true_iff_mp {a b : BitVec 64} :
    a.sle b = true ↔ a.toInt ≤ b.toInt := BitVec.sle_iff_toInt_le

public theorem bv64_sle_false_iff_mp {a b : BitVec 64} :
    a.sle b = false ↔ b.toInt < a.toInt := by
  have h := BitVec.sle_iff_toInt_le (x := a) (y := b)
  cases hc : a.sle b
  · simp only [hc, Bool.false_eq_true, false_iff] at h
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hc, true_iff] at h
    exact ⟨fun hf => (by cases hf), fun hlt => by omega⟩

public theorem bv64_sle0_mp {x : BitVec 64} (h : x.sle (0 : BitVec 64) = true) :
    x.toInt ≤ 0 := by
  have h1 := bv64_sle_true_iff_mp.mp h
  rwa [show (0 : BitVec 64).toInt = 0 from rfl] at h1

public theorem bv64_sgt0_mp {x : BitVec 64} (h : x.sle (0 : BitVec 64) = false) :
    0 < x.toInt := by
  have h1 := bv64_sle_false_iff_mp.mp h
  rwa [show (0 : BitVec 64).toInt = 0 from rfl] at h1

public theorem bv64_slt_true_iff_mp {a b : BitVec 64} :
    a.slt b = true ↔ a.toInt < b.toInt := BitVec.slt_iff_toInt_lt

public theorem bv64_slt_false_iff_mp {a b : BitVec 64} :
    a.slt b = false ↔ b.toInt ≤ a.toInt := by
  have h := BitVec.slt_iff_toInt_lt (x := a) (y := b)
  cases hc : a.slt b
  · simp only [hc, Bool.false_eq_true, false_iff] at h
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hc, true_iff] at h
    exact ⟨fun hf => (by cases hf), fun hle => by omega⟩

public theorem bv64_ofInt_mul_mp (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem bv64_ofInt_add_mp (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_add, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod_def]; omega

public theorem bv64_ofInt_sub_mp (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod_def]; omega

public theorem bv64_zero_sub_ofInt_mp (a : Int) :
    (0 : BitVec 64) - BitVec.ofInt 64 a = BitVec.ofInt 64 (-a) := by
  have h0 : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  rw [h0, bv64_ofInt_sub_mp]; simp

private theorem bv64_shift_le_iff_mp {v : Int} (hv : minkpInI64Range v)
    {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have h := bv64_ofInt_toNat_int_mp hv
  unfold minkpInI64Range at hv
  split at h
  · have hnat : (BitVec.ofInt 64 v).toNat = v.toNat := by omega
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hsum : (BitVec.ofInt 64 v).toNat + B =
        if (-(B : Int) ≤ v) then (v + (B : Int)).toNat + 2 ^ 64
        else (v + (B : Int) + 2 ^ 64).toNat := by split <;> omega
    rw [hsum]; split
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

public theorem bv64_coord_ok_mp {v : Int} (hv : minkpInI64Range v)
    (h : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    -bsp3dCoordBound ≤ v ∧ v ≤ bsp3dCoordBound := by
  have h1 : BitVec.toNat (262144 : BitVec 64) = 262144 := rfl
  have h2 : BitVec.toNat (524288 : BitVec 64) = 524288 := rfl
  rw [h1, h2] at h; exact (bv64_shift_le_iff_mp hv (B := 262144) (by omega)).mp (by omega)

public theorem bv64_coord_fail_mp {v : Int} (hv : minkpInI64Range v)
    (h : BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    ¬ (-bsp3dCoordBound ≤ v ∧ v ≤ bsp3dCoordBound) := by
  have h1 : BitVec.toNat (262144 : BitVec 64) = 262144 := rfl
  have h2 : BitVec.toNat (524288 : BitVec 64) = 524288 := rfl
  rw [h1, h2] at h; intro hb
  have hle := (bv64_shift_le_iff_mp hv (B := 262144) (by omega)).mpr hb; omega

public theorem bv64_planeD_ok_mp {v : Int} (hv : minkpInI64Range v)
    (h : ¬ BitVec.toNat (549755813888 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (274877906944 : BitVec 64)) % 2 ^ 64) :
    -bsp3dPlaneDBound ≤ v ∧ v ≤ bsp3dPlaneDBound := by
  have h1 : BitVec.toNat (274877906944 : BitVec 64) = 274877906944 := rfl
  have h2 : BitVec.toNat (549755813888 : BitVec 64) = 549755813888 := rfl
  rw [h1, h2] at h; exact (bv64_shift_le_iff_mp hv (B := 274877906944) (by omega)).mp (by omega)

public theorem bv64_planeD_fail_mp {v : Int} (hv : minkpInI64Range v)
    (h : BitVec.toNat (549755813888 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (274877906944 : BitVec 64)) % 2 ^ 64) :
    ¬ (-bsp3dPlaneDBound ≤ v ∧ v ≤ bsp3dPlaneDBound) := by
  have h1 : BitVec.toNat (274877906944 : BitVec 64) = 274877906944 := rfl
  have h2 : BitVec.toNat (549755813888 : BitVec 64) = 549755813888 := rfl
  rw [h1, h2] at h; intro hb
  have hle := (bv64_shift_le_iff_mp hv (B := 274877906944) (by omega)).mpr hb; omega

private theorem bv64_or_eq_zero_iff_mp (x y : BitVec 64) :
    (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getElem_eq; intro k hk
      have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢
      exact h1.1
    · apply BitVec.eq_of_getElem_eq; intro k hk
      have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢
      exact h1.2
  · rintro ⟨rfl, rfl⟩; rfl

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
  have hlt : (omBv.toNat >>> i.toNat) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h : (omBv.toNat >>> i.toNat) % 2 with
  | zero => simp
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; simp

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

public theorem minkpNodeArrayAt_append {p : BitVec 64} (xs ys : List Bsp3DNodeModel) :
    MinkpNodeArrayAt p (xs ++ ys) =
      (MinkpNodeArrayAt p xs ⋆ MinkpNodeArrayAt (p + BitVec.ofNat 64 (64 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil => funext m; simp only [List.nil_append, MinkpNodeArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
    funext m
    have hptr : p + 64#64 + BitVec.ofNat 64 (64 * xs.length) =
        p + BitVec.ofNat 64 (64 * (xs.length + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
    simp only [List.cons_append, MinkpNodeArrayAt, List.length_cons]
    rw [ih (p := p + 64#64), hptr]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem minkpNodeArrayAt_snoc {p : BitVec 64} (xs : List Bsp3DNodeModel)
    (x : Bsp3DNodeModel) :
    MinkpNodeArrayAt p (xs ++ [x]) =
      (MinkpNodeArrayAt p xs ⋆ MinkpNodeAt (p + BitVec.ofNat 64 (64 * xs.length)) x) := by
  rw [minkpNodeArrayAt_append]; simp only [MinkpNodeArrayAt]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem minkpNodeSlots_split_head {p : BitVec 64} {n : Nat} (hn : 0 < n) :
    MinkpNodeSlots p n = (MinkpNodeSlot p ⋆ MinkpNodeSlots (p + 64#64) (n - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; simp [MinkpNodeSlots]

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
      base + BitVec.ofNat 64 (64 * (xs.length + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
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
      MinkpNodeSlots (base + BitVec.ofNat 64 (64 * (xs.length + 1))) (rem - 1) ⋆ R) m8 := by
  have h0R : minkpInI64Range 0 := by unfold minkpInI64Range; omega
  exact minkpNodeSlots_append_one hrem minkpLeafIn h0R h0R h0R h0R (by decide) (by decide)
    (by decide) (by decide) hm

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
      MinkpNodeSlots (base + BitVec.ofNat 64 (64 * (xs.length + 1))) (rem - 1) ⋆ R) m8 := by
  have h0R : minkpInI64Range 0 := by unfold minkpInI64Range; omega
  exact minkpNodeSlots_append_one hrem minkpLeafOut h0R h0R h0R h0R (by decide) (by decide)
    (by decide) (by decide) hm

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
  unfold minkpIntAbs minkpInI64Range bsp3dCoordBound at *; split <;> omega

public theorem minkp_sup_le0_implies_not_bnd {pl : Plane3D} {mk : Nat} {hBv : BitVec 64}
    (hMk : mk ≤ 1) (hLe0 : hBv.toInt ≤ 0)
    (hOk : (pl.Bounded ∧ mk ≤ 1) → hBv = BitVec.ofInt 64 (minkpSupportNorm pl mk)) :
    ¬ pl.Bounded := fun hB => by
  have hEq := hOk ⟨hB, hMk⟩
  have hSB := minkpSupportNorm_bounds hB hMk (r := 1)
    ⟨by omega, by unfold minkpCoordBound bsp3dCoordBound; omega⟩
  have hHR : minkpInI64Range (minkpSupportNorm pl mk) := by
    unfold minkpInI64Range minkpCoordBound bsp3dCoordBound at *; split at hSB <;> omega
  have := congrArg BitVec.toInt hEq; rw [bv64_ofInt_toInt_mp hHR] at this; omega

public theorem minkp_sup_gt0_implies_bnd {pl : Plane3D} {mk : Nat} {hBv : BitVec 64}
    (hGt0 : 0 < hBv.toInt)
    (hFail : ¬ (pl.Bounded ∧ mk ≤ 1) → hBv = BitVec.ofInt 64 (-1)) :
    pl.Bounded ∧ mk ≤ 1 := by
  apply Classical.byContradiction; intro hNot
  have hEq := hFail hNot
  have hNeg1R : minkpInI64Range (-1) := by unfold minkpInI64Range; omega
  have := congrArg BitVec.toInt hEq; rw [bv64_ofInt_toInt_mp hNeg1R] at this; omega

public theorem minkp_nonzero_of_or_ne {pl : Plane3D}
    (hNe : ((BitVec.ofInt 64 pl.a ||| BitVec.ofInt 64 pl.b) ||| BitVec.ofInt 64 pl.c) ≠ 0#64) :
    pl.NonZero := by
  apply Classical.byContradiction; intro hAll; apply hNe
  have h1 : pl.a = 0 ∧ pl.b = 0 ∧ pl.c = 0 := by unfold Plane3D.NonZero at hAll; grind
  rw [h1.1, h1.2.1, h1.2.2]; rfl

public theorem minkp_not_nonzero_of_or_eq {pl : Plane3D}
    (haR : minkpInI64Range pl.a) (hbR : minkpInI64Range pl.b) (hcR : minkpInI64Range pl.c)
    (hEq : ((BitVec.ofInt 64 pl.a ||| BitVec.ofInt 64 pl.b) ||| BitVec.ofInt 64 pl.c) = 0#64) :
    ¬ pl.NonZero := by
  have ⟨ha0, hb0, hc0⟩ := (bv64_or3_eq_zero_iff_mp _ _ _).mp hEq
  have haZ := (bv64_ofInt_eq_zero_iff_mp haR).mp ha0
  have hbZ := (bv64_ofInt_eq_zero_iff_mp hbR).mp hb0
  have hcZ := (bv64_ofInt_eq_zero_iff_mp hcR).mp hc0
  intro hNz; rcases hNz with h | h | h <;> omega

public theorem minkp_open_false_of_ite_eq0 {b : Bool}
    (h : (if b = true then (1 : BitVec 64) else (0 : BitVec 64)) = (0 : BitVec 64)) :
    b = false := by
  cases b with
  | false => rfl
  | true => simp at h

public theorem minkp_open_true_of_ite_ne0 {b : Bool}
    (h : (if b = true then (1 : BitVec 64) else (0 : BitVec 64)) ≠ (0 : BitVec 64)) :
    b = true := by
  cases b with
  | false => simp at h
  | true => rfl

/-! ## 2. `brep_minkp_support_norm_wp` (`1`) -/

public theorem brep_minkp_support_norm_wp (Γ : Env) :
    ∀ xs m Q X, brepMinkpSupportNormSpec xs m Q X →
      Func.wp Γ brep_minkp_support_norm.body xs m Q X := by
  dsimp [brep_minkp_support_norm]
  rintro ⟨plPtr, mkBv, ⟨⟩⟩ m Q X ⟨pl, hPl, hQ⟩
  rcases hPl with ⟨haR, hbR, hcR, hdR, la, lb, lc, ld⟩
  have h0R : minkpInI64Range 0 := by unfold minkpInI64Range; omega
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have hNeg1 : (0#64 : BitVec 64) - 1#64 = BitVec.ofInt 64 (-1) := rfl
  have hFail : ¬ (pl.Bounded ∧ mkBv.toNat ≤ 1) → Q (0#64 - 1#64, ()) m :=
    fun hN => hQ _ (fun h => False.elim (hN h)) (fun _ => hNeg1)
  have hOk : ∀ rc, (pl.Bounded ∧ mkBv.toNat ≤ 1) →
      rc = BitVec.ofInt 64 (minkpSupportNorm pl mkBv.toNat) → Q (rc, ()) m :=
    fun rc hP hEq => hQ rc (fun _ => hEq) (fun hN => False.elim (hN hP))
  clear hQ
  unfold Func.wp brep_minkp_support_norm_body
  sym =>
  fsteps_nogrp
  · ftactic => apply hFail; rintro ⟨_, hmk⟩; omega
  ftactic =>
  have hMkLe : mkBv.toNat ≤ 1 := by omega
  sym =>
  ftactic => apply wp_load64_mp la
  fsteps_nogrp; ftactic => apply wp_load64_mp lb
  fsteps_nogrp; ftactic => apply wp_load64_mp lc
  fsteps_nogrp; ftactic => apply wp_load64_mp ld
  fsteps_nogrp
  · ftactic =>
      apply hFail; have h := bv64_coord_fail_mp haR (by assumption); rintro ⟨hB, _⟩;
      exact h ⟨hB.1, hB.2.1⟩
  · ftactic =>
      apply hFail; have h := bv64_coord_fail_mp hbR (by assumption); rintro ⟨hB, _⟩;
      exact h ⟨hB.2.2.1, hB.2.2.2.1⟩
  · ftactic =>
      apply hFail; have h := bv64_coord_fail_mp hcR (by assumption); rintro ⟨hB, _⟩;
      exact h ⟨hB.2.2.2.2.1, hB.2.2.2.2.2.1⟩
  · ftactic =>
      apply hFail; have h := minkp_not_nonzero_of_or_eq haR hbR hcR (by assumption); rintro ⟨hB, _⟩;
      exact h hB.2.2.2.2.2.2.2.2
  · ftactic =>
      apply hFail; have h := bv64_planeD_fail_mp hdR (by assumption); rintro ⟨hB, _⟩;
      exact h ⟨hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1⟩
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
            have hMk0 : mkBv.toNat = 0 := by
              have h := congrArg BitVec.toNat (by assumption : mkBv = 0); rwa [h0N] at h
            exact hOk _ ⟨hPlBnd, hMkLe⟩ (by
              rw [bv64_ofInt_add_mp, bv64_ofInt_add_mp]; unfold minkpSupportNorm; simp [hMk0])
        ftactic =>
        have hMk1 : mkBv.toNat = 1 := by
          have hNe : mkBv ≠ (0 : BitVec 64) := by assumption
          have hNe0 : mkBv.toNat ≠ 0 := fun h => hNe (BitVec.eq_of_toNat_eq (by rw [h, h0N]))
          omega
        let m1Val : Int :=
          if minkpIntAbs pl.b > minkpIntAbs pl.a then minkpIntAbs pl.b else minkpIntAbs pl.a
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
                dsimp only [m1Val] at hGe ⊢
                simp only [show ¬ ((if minkpIntAbs pl.a < minkpIntAbs pl.b then minkpIntAbs pl.b
                  else minkpIntAbs pl.a) < minkpIntAbs pl.c) by omega, ↓reduceIte]
        · intro Jm1 hJm1
          sym =>
          fsteps
          · ftactic =>
              have hLt := (bv64_ofInt_slt_true_iff_mp haaR habR).mp (by assumption)
              refine ⟨rfl, ?_⟩; dsimp only [m1Val];
                simp [show minkpIntAbs pl.b > minkpIntAbs pl.a by omega]
          · ftactic =>
              have hGe := (bv64_ofInt_slt_false_iff_mp haaR habR).mp (by assumption)
              refine ⟨rfl, ?_⟩; dsimp only [m1Val];
                simp [show ¬ minkpIntAbs pl.b > minkpIntAbs pl.a by omega]
      · intro Jc hJc
        sym =>
        fsteps
        · ftactic =>
            have hLt := (bv64_ofInt_slt_true_iff_mp hcR h0R).mp (by assumption); refine ⟨rfl, ?_⟩;
            rw [bv64_zero_sub_ofInt_mp]; unfold minkpIntAbs; simp [hLt]
        · ftactic =>
            have hGe := (bv64_ofInt_slt_false_iff_mp hcR h0R).mp (by assumption); refine ⟨rfl, ?_⟩;
            unfold minkpIntAbs; simp [show ¬ pl.c < 0 by omega]
    · intro Jb hJb
      sym =>
      fsteps
      · ftactic =>
          have hLt := (bv64_ofInt_slt_true_iff_mp hbR h0R).mp (by assumption); refine ⟨rfl, ?_⟩;
          rw [bv64_zero_sub_ofInt_mp]; unfold minkpIntAbs; simp [hLt]
      · ftactic =>
          have hGe := (bv64_ofInt_slt_false_iff_mp hbR h0R).mp (by assumption); refine ⟨rfl, ?_⟩;
          unfold minkpIntAbs; simp [show ¬ pl.b < 0 by omega]
  · intro Ja hJa
    sym =>
    fsteps
    · ftactic =>
        have hLt := (bv64_ofInt_slt_true_iff_mp haR h0R).mp (by assumption); refine ⟨rfl, ?_⟩;
        rw [bv64_zero_sub_ofInt_mp]; unfold minkpIntAbs; simp [hLt]
    · ftactic =>
        have hGe := (bv64_ofInt_slt_false_iff_mp haR h0R).mp (by assumption); refine ⟨rfl, ?_⟩;
        unfold minkpIntAbs; simp [show ¬ pl.a < 0 by omega]

/-! ## 3. `brep_minkp_offset_plane_linf_wp` (`2`) -/

public theorem brep_minkp_offset_plane_linf_wp (Γ : Env)
    (hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec) :
    ∀ xs m Q X, brepMinkpOffsetPlaneLinfSpec xs m Q X →
      Func.wp Γ brep_minkp_offset_plane_linf.body xs m Q X := by
  dsimp [brep_minkp_offset_plane_linf]
  rintro ⟨inPtr, rBv, mkBv, dirBv, outPtr, ⟨⟩⟩ m Q X ⟨pl, R, hm0, hRro, hQ⟩
  have hPlRo := minkpPlaneRoAt_frame hm0 hRro
  have hrR := bv64_toInt_inRange_mp rBv
  have h1R : minkpInI64Range 1 := by unfold minkpInI64Range; omega
  have hMaxR : minkpInI64Range 262144 := by unfold minkpInI64Range; omega
  have h0R : minkpInI64Range 0 := by unfold minkpInI64Range; omega
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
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
  unfold Func.wp brep_minkp_offset_plane_linf_body
  sym =>
  fsteps_nogrp
  · ftactic => apply hFail6; intro h; have := h.2.2.2.1; omega
  · ftactic =>
      apply hFail6;
      have hLt := (bv64_ofInt_slt_true_iff_mp hrR h1R).mp (by rwa [BitVec.ofInt_toInt]); intro h;
      have := h.2.1.1; omega
  · ftactic =>
      apply hFail6;
      have hGt := (bv64_ofInt_slt_true_iff_mp hMaxR hrR).mp (by rwa [BitVec.ofInt_toInt]); intro h;
      have := h.2.1.2; unfold minkpCoordBound bsp3dCoordBound at this; omega
  ftactic =>
  have hDirLe : dirBv.toNat ≤ 1 := by omega
  have hrOk : minkpValidRadius rBv.toInt :=
    ⟨(bv64_ofInt_slt_false_iff_mp hrR h1R).mp (by rwa [BitVec.ofInt_toInt]),
     (bv64_ofInt_slt_false_iff_mp hMaxR hrR).mp (by rwa [BitVec.ofInt_toInt])⟩
  apply wp_call_of_spec; apply hSup; dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
  refine ⟨pl, hPlRo, fun hBv hOkSup hFailSup => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic =>
      apply hFail6; intro h
      exact minkp_sup_le0_implies_not_bnd h.2.2.1 (bv64_sle0_mp (by assumption)) hOkSup h.1
  ftactic =>
  have hPlMk := minkp_sup_gt0_implies_bnd (bv64_sgt0_mp (by assumption)) hFailSup
  have hEqH : hBv = BitVec.ofInt 64 (minkpSupportNorm pl mkBv.toNat) := hOkSup hPlMk
  have hSB := minkpSupportNorm_bounds hPlMk.1 hPlMk.2 hrOk
  rcases hPlRo with ⟨haR, hbR, hcR, hdR, la, lb, lc, ld⟩
  let outPl := minkpOffsetPlane pl rBv.toInt mkBv.toNat dirBv.toNat
  have hOutDR : minkpInI64Range outPl.d := by
    dsimp only [outPl]; unfold minkpOffsetPlane minkpInI64Range; dsimp only; split <;> omega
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
        apply hFail6; have hBadD := bv64_planeD_fail_mp hOutDR (by assumption)
        intro h; exact hBadD ⟨h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩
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
        have hD1 : dirBv.toNat = 1 := by
          have h := congrArg BitVec.toNat (by assumption : dirBv = 1); rwa [h1N] at h
        refine ⟨rfl, ?_⟩
        rw [hEqH, ← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_mul_mp, bv64_ofInt_sub_mp]
        dsimp only [outPl]; unfold minkpOffsetPlane; simp [hD1]
    · ftactic =>
        have hD0 : dirBv.toNat = 0 := by
          have hNe : dirBv ≠ (1 : BitVec 64) := by assumption
          have hNe1 : dirBv.toNat ≠ 1 := fun h => hNe (BitVec.eq_of_toNat_eq (by rw [h, h1N]))
          omega
        refine ⟨rfl, ?_⟩
        rw [hEqH, ← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_mul_mp, bv64_ofInt_add_mp]
        dsimp only [outPl]; unfold minkpOffsetPlane; simp [hD0]

/-! ## 4. `brep_minkp_check_offset_planes_wp` (`3`) -/

public theorem brep_minkp_check_offset_planes_wp (Γ : Env)
    (hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec) :
    ∀ xs m Q X, brepMinkpCheckOffsetPlanesSpec xs m Q X →
      Func.wp Γ brep_minkp_check_offset_planes.body xs m Q X := by
  dsimp [brep_minkp_check_offset_planes]
  rintro ⟨planesPtr, nBv, rBv, mkBv, dirBv, omBv, ⟨⟩⟩ m Q X ⟨planes, rfl, hArr, hQ⟩
  have hLen64 := bv64_ofNat_toNat_mp (n := planes.length) (by have := hArr.1; omega)
  have hrR := bv64_toInt_inRange_mp rBv
  have h1R : minkpInI64Range 1 := by unfold minkpInI64Range; omega
  have hMaxR : minkpInI64Range 262144 := by unfold minkpInI64Range; omega
  have h0R : minkpInI64Range 0 := by unfold minkpInI64Range; omega
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h64N : BitVec.toNat (64 : BitVec 64) = 64 := rfl
  have hMaxP : minkpMaxPlanes = 0x03FFFFFF := rfl
  have hMaxPN : BitVec.toNat (0x03FFFFFF : BitVec 64) = 0x03FFFFFF := rfl
  let P := minkpOffsetPlanesOk planes rBv.toInt mkBv.toNat dirBv.toNat omBv.toNat
  have hFail6 : ¬ P → Q (6#64, ()) m := fun hN => hQ 6#64 (Or.inr rfl) (fail6_iff_mp hN)
  have hOkRet : P → Q (1#64, ()) m := fun hP => hQ 1#64 (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩
  clear hQ
  unfold Func.wp brep_minkp_check_offset_planes_body
  sym =>
  fsteps_nogrp
  · ftactic =>
      apply hFail6; intro h;
      have := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 planes.length = 0);
      rw [hLen64, h0N] at this; have := h.1; omega
  · ftactic => apply hFail6; intro h; have := h.2.1; omega
  · ftactic => apply hFail6; intro h; have := h.2.2.2.2.1; omega
  · ftactic =>
      apply hFail6;
      have hLt := (bv64_ofInt_slt_true_iff_mp hrR h1R).mp (by rwa [BitVec.ofInt_toInt]); intro h;
      have := h.2.2.1.1; omega
  · ftactic =>
      apply hFail6;
      have hGt := (bv64_ofInt_slt_true_iff_mp hMaxR hrR).mp (by rwa [BitVec.ofInt_toInt]); intro h;
      have := h.2.2.1.2; unfold minkpCoordBound bsp3dCoordBound at this; omega
  · ftactic => apply hFail6; intro h; have := h.2.2.2.1; omega
  ftactic =>
  have hLenPos : 0 < planes.length := Classical.byContradiction fun h0 => by
    have hNe0 : BitVec.ofNat 64 planes.length ≠ 0#64 := by assumption
    have hz : planes.length = 0 := by omega
    exact hNe0 (by simp [hz])
  have hLenMax : planes.length ≤ minkpMaxPlanes := by omega
  have hDirLe : dirBv.toNat ≤ 1 := by omega
  have hMkLe : mkBv.toNat ≤ 1 := by omega
  have hrOk : minkpValidRadius rBv.toInt :=
    ⟨(bv64_ofInt_slt_false_iff_mp hrR h1R).mp (by rwa [BitVec.ofInt_toInt]),
     (bv64_ofInt_slt_false_iff_mp hMaxR hrR).mp (by rwa [BitVec.ofInt_toInt])⟩
  floop_inv
    (inv := fun (i, ()) ml =>
      ml = m ∧ i.toNat ≤ planes.length ∧
      ∀ (k : Nat) (hk : k < i.toNat) (hkL : k < planes.length),
        (planes[k]'hkL).Bounded ∧
        (minkpMaskedPlane (planes[k]'hkL) rBv.toInt mkBv.toNat dirBv.toNat omBv.toNat k).Bounded)
    (μ := fun (i, ()) => planes.length - i.toNat)
  · fjump; refine ⟨rfl, by omega, fun k hk _ => by rw [h0N] at hk; omega⟩
  rename_i ih hiLe hPre
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt : i.toNat < planes.length := by omega
      have hi1Nat := bv64_add1_toNat_mp (x := i) (by omega)
      have hPlRo := minkpPlaneRoArr_at_bv hArr i hiLt
      let curPl := planes[i.toNat]'hiLt
      apply wp_call_of_spec; apply hSup; dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
      refine ⟨curPl, hPlRo, fun hBv hOkSup hFailSup => ?_⟩
      sym =>
      fsteps_nogrp
      · ftactic =>
          apply hFail6; intro h
          exact minkp_sup_le0_implies_not_bnd hMkLe (bv64_sle0_mp (by assumption)) hOkSup
            (h.2.2.2.2.2 i.toNat hiLt).1
      ftactic =>
      have hCurBnd : curPl.Bounded :=
        (minkp_sup_gt0_implies_bnd (bv64_sgt0_mp (by assumption)) hFailSup).1
      have hEqH : hBv = BitVec.ofInt 64 (minkpSupportNorm curPl mkBv.toNat) :=
        hOkSup ⟨hCurBnd, hMkLe⟩
      have hSB := minkpSupportNorm_bounds hCurBnd hMkLe hrOk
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
          · ftactic => have hI1 := hi1Nat; omega
          ftactic =>
          have hI1 := hi1Nat
          refine ⟨rfl, by omega, fun k hk hkL => ?_⟩
          by_cases hki : k < i.toNat
          · exact hPre k hki hkL
          · have hEqk : k = i.toNat := by omega
            subst hEqk; exact ⟨hCurBnd, hMaskBnd⟩
        · intro Ji hJi
          sym =>
          fsteps_nogrp
          · ftactic =>
              have hClosed : minkpIsOpenFace omBv.toNat i.toNat = false :=
                minkp_open_false_of_ite_eq0 (by assumption)
              rcases hPlRo with ⟨_, _, _, _, _, _, _, ld⟩
              let offPl := minkpOffsetPlane curPl rBv.toInt mkBv.toNat dirBv.toNat
              have hOffDR : minkpInI64Range offPl.d := by
                dsimp only [offPl]; unfold minkpOffsetPlane minkpInI64Range; dsimp only;
                  split <;> omega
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
                    intro h; have hMB := (h.2.2.2.2.2 i.toNat hiLt).2;
                      unfold minkpMaskedPlane at hMB
                    simp only [hClosed, Bool.false_eq_true, ↓reduceIte] at hMB
                    exact hBadD ⟨hMB.2.2.2.2.2.2.1, hMB.2.2.2.2.2.2.2.1⟩
                ftactic =>
                have hOkD := bv64_planeD_ok_mp hOffDR (by assumption)
                have hOffBnd : offPl.Bounded := by
                  rcases hCurBnd with ⟨a1, a2, b1, b2, c1, c2, _, _, hnz⟩
                  exact ⟨a1, a2, b1, b2, c1, c2, hOkD.1, hOkD.2, hnz⟩
                have hMaskBnd :
                    (minkpMaskedPlane curPl rBv.toInt mkBv.toNat dirBv.toNat omBv.toNat
                      i.toNat).Bounded := by
                  unfold minkpMaskedPlane; simp only [hClosed, Bool.false_eq_true, ↓reduceIte];
                    exact hOffBnd
                exact ⟨rfl, hMaskBnd⟩
              · intro Jd hJd
                sym =>
                fsteps
                · ftactic =>
                    have hD1 : dirBv.toNat = 1 := by
                      have h := congrArg BitVec.toNat (by assumption : dirBv = 1); rwa [h1N] at h
                    refine ⟨rfl, ?_⟩
                    rw [hEqH, ← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_mul_mp, bv64_ofInt_sub_mp]
                    dsimp only [offPl]; unfold minkpOffsetPlane; simp [hD1]; rfl
                · ftactic =>
                    have hD0 : dirBv.toNat = 0 := by
                      have hNe : dirBv ≠ (1 : BitVec 64) := by assumption
                      have hNe1 : dirBv.toNat ≠ 1 :=
                        fun h => hNe (BitVec.eq_of_toNat_eq (by rw [h, h1N]))
                      omega
                    refine ⟨rfl, ?_⟩
                    rw [hEqH, ← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_mul_mp, bv64_ofInt_add_mp]
                    dsimp only [offPl]; unfold minkpOffsetPlane; simp [hD0]; rfl
          · ftactic =>
              have hOpen : minkpIsOpenFace omBv.toNat i.toNat = true :=
                minkp_open_true_of_ite_ne0 (by assumption)
              have hMaskBnd :
                  (minkpMaskedPlane curPl rBv.toInt mkBv.toNat dirBv.toNat omBv.toNat
                    i.toNat).Bounded := by
                unfold minkpMaskedPlane; simp only [hOpen, ↓reduceIte]; exact hCurBnd
              exact ⟨rfl, hMaskBnd⟩
      · intro Jo hJo
        sym =>
        fsteps
        · ftactic => exact ⟨rfl, bv64_open_mask_bit_mp omBv i (by omega)⟩
        · ftactic => refine ⟨rfl, ?_⟩; unfold minkpIsOpenFace; simp [show ¬ i.toNat < 64 by omega]
  ftactic =>
  have hiEnd : i.toNat = planes.length := by omega
  exact hOkRet ⟨hLenPos, hLenMax, hrOk, hMkLe, hDirLe, fun k hk => hPre k (by omega) hk⟩

/-! ## 5. `brep_minkp_check_hspace_bounds_wp` (`4`) -/

public theorem brep_minkp_check_hspace_bounds_wp (Γ : Env)
    (hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec) :
    ∀ xs m Q X, brepMinkpCheckHspaceBoundsSpec xs m Q X →
      Func.wp Γ brep_minkp_check_hspace_bounds.body xs m Q X := by
  dsimp [brep_minkp_check_hspace_bounds]
  rintro ⟨planesPtr, nBv, witPtr, ⟨⟩⟩ m Q X ⟨planes, wit, rfl, hArr, hWit, hQ⟩
  have hLen64 := bv64_ofNat_toNat_mp (n := planes.length) (by have := hArr.1; omega)
  have h0R : minkpInI64Range 0 := by unfold minkpInI64Range; omega
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have hMaxP : minkpMaxPlanes = 0x03FFFFFF := rfl
  have hMaxPN : BitVec.toNat (0x03FFFFFF : BitVec 64) = 0x03FFFFFF := rfl
  rcases hWit with ⟨hxR, hyR, hzR, _, lx, ly, lz, _⟩
  let P := MinkpHspaceBoundsOk planes wit.pt
  have hFail6 : ¬ P → Q (6#64, ()) m := fun hN => hQ 6#64 (Or.inr rfl) (fail6_iff_mp hN)
  have hOkRet : P → Q (1#64, ()) m := fun hP => hQ 1#64 (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩
  clear hQ
  unfold Func.wp brep_minkp_check_hspace_bounds_body
  sym =>
  fsteps_nogrp
  · ftactic =>
      apply hFail6; intro h;
      have := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 planes.length = 0);
      rw [hLen64, h0N] at this; have := h.1; omega
  · ftactic => apply hFail6; intro h; have := h.2.1; omega
  ftactic =>
  have hLenPos : 0 < planes.length := Classical.byContradiction fun h0 => by
    have hNe0 : BitVec.ofNat 64 planes.length ≠ 0#64 := by assumption
    have hz : planes.length = 0 := by omega
    exact hNe0 (by simp [hz])
  have hLenMax : planes.length ≤ minkpMaxPlanes := by omega
  sym =>
  ftactic => apply wp_load64_mp lx
  fsteps_nogrp; ftactic => apply wp_load64_mp ly
  fsteps_nogrp; ftactic => apply wp_load64_mp lz
  fsteps_nogrp
  · ftactic =>
      apply hFail6; have h := bv64_coord_fail_mp hxR (by assumption); intro hp;
      exact h ⟨hp.2.2.1.1, hp.2.2.1.2.1⟩
  · ftactic =>
      apply hFail6; have h := bv64_coord_fail_mp hyR (by assumption); intro hp;
      exact h ⟨hp.2.2.1.2.2.1, hp.2.2.1.2.2.2.1⟩
  · ftactic =>
      apply hFail6; have h := bv64_coord_fail_mp hzR (by assumption); intro hp;
      exact h ⟨hp.2.2.1.2.2.2.2.1, hp.2.2.1.2.2.2.2.2⟩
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
  · fjump; refine ⟨rfl, by omega, fun k hk _ => by rw [h0N] at hk; omega⟩
  rename_i ih hiLe hPre
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt : i.toNat < planes.length := by omega
      have hi1Nat := bv64_add1_toNat_mp (x := i) (by omega)
      have hPlRo := minkpPlaneRoArr_at_bv hArr i hiLt
      let curPl := planes[i.toNat]'hiLt
      apply wp_call_of_spec; apply hSup; dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
      refine ⟨curPl, hPlRo, fun hBv hOkSup hFailSup => ?_⟩
      sym =>
      fsteps_nogrp
      · ftactic =>
          apply hFail6; intro h
          exact minkp_sup_le0_implies_not_bnd (by omega) (bv64_sle0_mp (by assumption)) hOkSup
            (h.2.2.2 i.toNat hiLt).1
      ftactic =>
      have hCurBnd : curPl.Bounded :=
        (minkp_sup_gt0_implies_bnd (bv64_sgt0_mp (by assumption)) hFailSup).1
      have hEvB := evalPlaneInt_in_i64 hPtBnd hCurBnd
      have hEvR : minkpInI64Range (evalPlaneInt wit.pt curPl) :=
        ⟨hEvB.2.2.2.2.2.2.2.2.2.2.2.2.1, hEvB.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      rcases hPlRo with ⟨_, _, _, _, la, lb, lc, ld⟩
      sym =>
      fsteps_nogrp; ftactic => apply wp_load64_mp la
      fsteps_nogrp; ftactic => apply wp_load64_mp lb
      fsteps_nogrp; ftactic => apply wp_load64_mp lc
      fsteps_nogrp; ftactic => apply wp_load64_mp ld
      fsteps_nogrp
      · ftactic =>
          apply hFail6
          have hValEq : BitVec.ofInt 64 curPl.a * BitVec.ofInt 64 wit.x +
              BitVec.ofInt 64 curPl.b * BitVec.ofInt 64 wit.y +
              BitVec.ofInt 64 curPl.c * BitVec.ofInt 64 wit.z +
              BitVec.ofInt 64 curPl.d = BitVec.ofInt 64 (evalPlaneInt wit.pt curPl) := by
            rw [bv64_ofInt_mul_mp, bv64_ofInt_mul_mp, bv64_ofInt_mul_mp,
                bv64_ofInt_add_mp, bv64_ofInt_add_mp, bv64_ofInt_add_mp]; rfl
          have hGe0 : 0 ≤ evalPlaneInt wit.pt curPl := by
            have hT : (0 : BitVec 64).sle (BitVec.ofInt 64 (evalPlaneInt wit.pt curPl)) = true := by
              rw [← hValEq]; assumption
            have h := bv64_sle_true_iff_mp.mp hT
            rw [bv64_ofInt_toInt_mp hEvR, show (0 : BitVec 64).toInt = 0 from rfl] at h; exact h
          dsimp only [curPl] at hGe0; intro h; have := (h.2.2.2 i.toNat hiLt).2; omega
      · ftactic => have hI1 := hi1Nat; omega
      ftactic =>
      have hValEq : BitVec.ofInt 64 curPl.a * BitVec.ofInt 64 wit.x +
          BitVec.ofInt 64 curPl.b * BitVec.ofInt 64 wit.y +
          BitVec.ofInt 64 curPl.c * BitVec.ofInt 64 wit.z +
          BitVec.ofInt 64 curPl.d = BitVec.ofInt 64 (evalPlaneInt wit.pt curPl) := by
        rw [bv64_ofInt_mul_mp, bv64_ofInt_mul_mp, bv64_ofInt_mul_mp,
            bv64_ofInt_add_mp, bv64_ofInt_add_mp, bv64_ofInt_add_mp]; rfl
      have hLt0 : evalPlaneInt wit.pt curPl < 0 := by
        have hF : (0 : BitVec 64).sle (BitVec.ofInt 64 (evalPlaneInt wit.pt curPl)) = false := by
          rw [← hValEq]; assumption
        have h := bv64_sle_false_iff_mp.mp hF
        rw [bv64_ofInt_toInt_mp hEvR, show (0 : BitVec 64).toInt = 0 from rfl] at h; exact h
      have hI1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := hi1Nat
      refine ⟨rfl, by omega, fun k hk hkL => ?_⟩
      by_cases hki : k < i.toNat
      · exact hPre k hki hkL
      · have hEqk : k = i.toNat := by omega
        subst hEqk; exact ⟨hCurBnd, hLt0⟩
  ftactic =>
  have hiEnd : i.toNat = planes.length := by omega
  exact hOkRet ⟨hLenPos, hLenMax, hPtBnd, fun k hk => hPre k (by omega) hk⟩

/-! ## 6. `brep_minkp_build_hspace_bsp_wp` (`5`) -/

private theorem minkp_internals_take_succ (planes : List Plane3D) {i : Nat}
  (hi : i < planes.length) :
    let internals := (List.range planes.length).map fun k =>
      minkpInternalNode (planes.getD k default) (k + 1) (planes.length + 1)
    internals.take (i + 1) =
      internals.take i ++ [minkpInternalNode (planes[i]'hi) (i + 1) (planes.length + 1)] := by
  dsimp only; rw [List.take_succ_eq_append_getElem (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, hi]

public theorem brep_minkp_build_hspace_bsp_wp (Γ : Env)
    (hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec) :
    ∀ xs m Q X, brepMinkpBuildHspaceBspSpec xs m Q X →
      Func.wp Γ brep_minkp_build_hspace_bsp.body xs m Q X := by
  dsimp [brep_minkp_build_hspace_bsp]
  rintro ⟨planesPtr, nBv, outPtr, ⟨⟩⟩ m Q X ⟨planes, dstPtr, cap, count0, pad, R,
    rfl, hCap57, hm0, hRro, hQ⟩
  have hArr0 := minkpPlaneRoArrayAt_frame
    (fperm% hm0 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆ MinkpNodeSlots dstPtr cap) ⋆ R) m)
      hRro
  have hLen64 := bv64_ofNat_toNat_mp (n := planes.length) (by have := hArr0.1; omega)
  have h0R : minkpInI64Range 0 := by unfold minkpInI64Range; omega
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have hMaxP : minkpMaxPlanes = 0x03FFFFFF := rfl
  have hMaxPN : BitVec.toNat (0x03FFFFFF : BitVec 64) = 0x03FFFFFF := rfl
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
  unfold Func.wp brep_minkp_build_hspace_bsp_body
  sym =>
  fsteps_nogrp
  · ftactic =>
      apply hFail6; rintro ⟨h, _⟩;
      have := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 planes.length = 0);
      rw [hLen64, h0N] at this; have := h.1; omega
  · ftactic => apply hFail6; rintro ⟨h, _⟩; have := h.2.1; omega
  ftactic =>
  have hLenPos : 0 < planes.length := Classical.byContradiction fun h0 => by
    have hNe0 : BitVec.ofNat 64 planes.length ≠ 0#64 := by assumption
    have hz : planes.length = 0 := by omega
    exact hNe0 (by simp [hz])
  have hLenMax : planes.length ≤ minkpMaxPlanes := by omega
  floop_inv
    (inv := fun (k, ()) ml =>
      ml = m ∧ k.toNat ≤ planes.length ∧
      ∀ (j : Nat) (hj : j < k.toNat) (hjL : j < planes.length), (planes[j]'hjL).Bounded)
    (μ := fun (k, ()) => planes.length - k.toNat)
  · fjump; refine ⟨rfl, by omega, fun j hj _ => by rw [h0N] at hj; omega⟩
  rename_i ih hkLe hPre
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hkLt : k.toNat < planes.length := by omega
      have hk1Nat := bv64_add1_toNat_mp (x := k) (by omega)
      have hPlRo := minkpPlaneRoArr_at_bv hArr0 k hkLt
      let curPl := planes[k.toNat]'hkLt
      apply wp_call_of_spec; apply hSup; dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
      refine ⟨curPl, hPlRo, fun hBv hOkSup hFailSup => ?_⟩
      sym =>
      fsteps_nogrp
      · ftactic =>
          apply hFail6; rintro ⟨h, _⟩
          exact minkp_sup_le0_implies_not_bnd (by omega) (bv64_sle0_mp (by assumption)) hOkSup
            (h.2.2 k.toNat hkLt)
      · ftactic => have hK1 := hk1Nat; omega
      ftactic =>
      have hCurBnd : curPl.Bounded :=
        (minkp_sup_gt0_implies_bnd (bv64_sgt0_mp (by assumption)) hFailSup).1
      have hK1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 := hk1Nat
      refine ⟨rfl, by omega, fun j hj hjL => ?_⟩
      by_cases hjk : j < k.toNat
      · exact hPre j hjk hjL
      · have hEqj : j = k.toNat := by omega
        subst hEqj; exact hCurBnd
  ftactic =>
  have hkEnd : k.toNat = planes.length := by omega
  have hAllBnd : ∀ (j : Nat) (hj : j < planes.length), (planes[j]'hj).Bounded :=
    fun j hj => hPre j (by omega) hj
  obtain ⟨hCap64, _, _, lDst, lCap⟩ :=
    minkpBufAt_loads (fperm% hm0 : (MinkpBufAt outPtr dstPtr cap count0 pad ⋆ _) m)
  have hCapToN := bv64_ofNat_toNat_mp hCap64
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have hTotToN : (BitVec.ofNat 64 planes.length + (2 : BitVec 64)).toNat = planes.length + 2 := by
    rw [BitVec.toNat_add, hLen64, h2N, Nat.mod_eq_of_lt (by omega)]
  have hOutLeafToN : (BitVec.ofNat 64 planes.length + (1 : BitVec 64)).toNat = planes.length + 1 :=
    by
    rw [BitVec.toNat_add, hLen64, show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
  sym =>
  fsteps_nogrp; ftactic => dsimp only; apply wp_load64_mp lDst
  fsteps_nogrp; ftactic => dsimp only; apply wp_load64_mp lCap
  fsteps_nogrp
  · ftactic => apply hFail5; rintro ⟨_, hc⟩; omega
  ftactic =>
  have hCapOk : planes.length + 2 ≤ cap := by omega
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
  · fjump; refine ⟨by omega, ?_⟩; rw [h0N]
    simp only [List.take_zero, MinkpNodeArrayAt, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    fperm hm0
  rename_i ml2 ih2 hiLe2 hInv2
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt : i.toNat < planes.length := by omega
      have hi1Nat := bv64_add1_toNat_mp (x := i) (by omega)
      have hArrCur := minkpPlaneRoArrayAt_frame
        (fperm% hInv2 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆
          MinkpNodeArrayAt dstPtr (internals.take i.toNat) ⋆
          MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat)) (cap - i.toNat)) ⋆ R) ml2) hRro
      have hPlRo := minkpPlaneRoArr_at_bv hArrCur i hiLt
      rcases hPlRo with ⟨haR, hbR, hcR, hdR, la, lb, lc, ld⟩
      let nd := minkpInternalNode (planes[i.toNat]'hiLt) (i.toNat + 1) (planes.length + 1)
      have hTakeLen : (internals.take i.toNat).length = i.toNat :=
        List.length_take_of_le (by omega)
      have hStep := minkpNodeSlots_append_one (base := dstPtr) (xs := internals.take i.toNat)
        (rem := cap - i.toNat) (by omega) nd haR hbR hcR hdR
        (by simp [nd, minkpInternalNode]) (by simp [nd, minkpInternalNode])
        (by simp [nd, minkpInternalNode]; omega) (by simp [nd, minkpInternalNode]; omega)
        (by rw [hTakeLen]; fperm hInv2)
      rw [hTakeLen, ← bv64_mul64_mp dstPtr i] at hStep
      obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hNext⟩ := hStep
      have hCnEq : i + (1 : BitVec 64) = BitVec.ofNat 64 (i.toNat + 1) :=
        BitVec.eq_of_toNat_eq (by rw [hi1Nat, bv64_ofNat_toNat_mp (by omega)])
      have hCpEq : BitVec.ofNat 64 planes.length + (1 : BitVec 64) =
          BitVec.ofNat 64 (planes.length + 1) :=
        BitVec.eq_of_toNat_eq (by rw [hOutLeafToN, bv64_ofNat_toNat_mp (by omega)])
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
      · ftactic => omega
      ftactic =>
      have hI1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := hi1Nat
      refine ⟨by omega, ?_⟩
      rw [hI1, minkp_internals_take_succ planes hiLt,
          show cap - (i.toNat + 1) = cap - i.toNat - 1 by omega]
      rw [show BitVec.ofNat 64 nd.childPos = BitVec.ofNat 64 (planes.length + 1) from rfl] at hNext
      fperm hNext
  ftactic =>
  have hiEnd : i.toNat = planes.length := by omega
  rw [hiEnd] at hInv2
  rw [show internals.take planes.length = internals by rw [← hIntLen, List.take_length]] at hInv2
  have hStepIn := minkpNodeSlots_append_leafIn (base := dstPtr) (xs := internals)
    (rem := cap - planes.length) (by omega) (by rw [hIntLen]; fperm hInv2)
  rw [hIntLen] at hStepIn
  have hPtrN : dstPtr + BitVec.ofNat 64 planes.length * (64 : BitVec 64) =
      dstPtr + BitVec.ofNat 64 (64 * planes.length) := by rw [bv64_mul64_mp, hLen64]
  rw [← hPtrN] at hStepIn
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hmIn⟩ := hStepIn
  have hInLen : (internals ++ [minkpLeafIn]).length = planes.length + 1 := by simp [hIntLen]
  have hStepOut := minkpNodeSlots_append_leafOut (base := dstPtr) (xs := internals ++ [minkpLeafIn])
    (rem := cap - planes.length - 1) (by omega) (by rw [hInLen]; fperm hmIn)
  rw [hInLen] at hStepOut
  have hPtrN1 : dstPtr + (BitVec.ofNat 64 planes.length + (1 : BitVec 64)) * (64 : BitVec 64) =
      dstPtr + BitVec.ofNat 64 (64 * (planes.length + 1)) := by rw [bv64_mul64_mp, hOutLeafToN]
  rw [← hPtrN1] at hStepOut
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hmOut⟩ := hStepOut
  have hTotEq : BitVec.ofNat 64 planes.length + (2 : BitVec 64) =
      BitVec.ofNat 64 (planes.length + 2) :=
    BitVec.eq_of_toNat_eq (by rw [hTotToN, bv64_ofNat_toNat_mp (by omega)])
  obtain ⟨okCnt, hmFin⟩ := minkpBufAt_store_count_rhs (planes.length + 2) (by omega) hmOut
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
  rw [hBuildEq, show cap - planes.length - 1 - 1 = cap - (planes.length + 2) by omega] at hmFin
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
  rw [List.take_succ_eq_append_getElem (by simp [hEL]; omega)]
  simp [minkpMaskedPlanes, List.getD_eq_getElem?_getD, hi]

public theorem brep_minkp_produce_erode_bsp_wp (Γ : Env)
    (hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec)
    (hChk : Γ.Has "brep_minkp_check_offset_planes" brepMinkpCheckOffsetPlanesSpec) :
    ∀ xs m Q X, brepMinkpProduceErodeBspSpec xs m Q X →
      Func.wp Γ brep_minkp_produce_erode_bsp.body xs m Q X := by
  dsimp [brep_minkp_produce_erode_bsp]
  rintro ⟨planesPtr, nBv, rBv, mkBv, omBv, outPtr, ⟨⟩⟩ m Q X ⟨planes, dstPtr, cap, count0, pad, R,
    rfl, hCap57, hm0, hRro, hQ⟩
  have hArr0 := minkpPlaneRoArrayAt_frame
    (fperm% hm0 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆ MinkpNodeSlots dstPtr cap) ⋆ R) m)
      hRro
  have hLen64 := bv64_ofNat_toNat_mp (n := planes.length) (by have := hArr0.1; omega)
  have h0R : minkpInI64Range 0 := by unfold minkpInI64Range; omega
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h64N : BitVec.toNat (64 : BitVec 64) = 64 := rfl
  have hMaxP : minkpMaxPlanes = 0x03FFFFFF := rfl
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
  unfold Func.wp brep_minkp_produce_erode_bsp_body
  apply wp_call_of_spec; apply hChk; dsimp only [vals, Arg.val, brepMinkpCheckOffsetPlanesSpec]
  refine ⟨planes, rfl, hArr0, fun rcChk _ hIffChk => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => apply hFail6; rintro ⟨h, _⟩; exact (by assumption : rcChk ≠ 1#64) (hIffChk.mpr h)
  ftactic =>
  have hOk : minkpOffsetPlanesOk planes rBv.toInt mkBv.toNat 0 omBv.toNat :=
    hIffChk.mp (by assumption)
  have hLenPos := hOk.1; have hLenMax := hOk.2.1; have hMkLe := hOk.2.2.2.1
  obtain ⟨hCap64, _, _, lDst, lCap⟩ :=
    minkpBufAt_loads (fperm% hm0 : (MinkpBufAt outPtr dstPtr cap count0 pad ⋆ _) m)
  have hCapToN := bv64_ofNat_toNat_mp hCap64
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have hTotToN : (BitVec.ofNat 64 planes.length + (2 : BitVec 64)).toNat = planes.length + 2 := by
    rw [BitVec.toNat_add, hLen64, h2N, Nat.mod_eq_of_lt (by omega)]
  have hOutLeafToN : (BitVec.ofNat 64 planes.length + (1 : BitVec 64)).toNat = planes.length + 1 :=
    by
    rw [BitVec.toNat_add, hLen64, show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
  sym =>
  fsteps_nogrp; ftactic => dsimp only; apply wp_load64_mp lDst
  fsteps_nogrp; ftactic => dsimp only; apply wp_load64_mp lCap
  fsteps_nogrp
  · ftactic => apply hFail5; rintro ⟨_, hc⟩; omega
  ftactic =>
  have hCapOk : planes.length + 2 ≤ cap := by omega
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
  · fjump; refine ⟨by omega, ?_⟩; rw [h0N]
    simp only [List.take_zero, MinkpNodeArrayAt, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    fperm hm0
  rename_i ml2 ih2 hiLe2 hInv2
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt : i.toNat < planes.length := by omega
      have hi1Nat := bv64_add1_toNat_mp (x := i) (by omega)
      have hArrCur := minkpPlaneRoArrayAt_frame
        (fperm% hInv2 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆
          MinkpNodeArrayAt dstPtr (internals.take i.toNat) ⋆
          MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat)) (cap - i.toNat)) ⋆ R) ml2) hRro
      have hPlRo := minkpPlaneRoArr_at_bv hArrCur i hiLt
      have ⟨haR, hbR, hcR, hdR, la, lb, lc, ld⟩ := hPlRo
      let curPl := planes[i.toNat]'hiLt
      let effPl := minkpMaskedPlane curPl rBv.toInt mkBv.toNat 0 omBv.toNat i.toNat
      have hCurBnd := (hOk.2.2.2.2.2 i.toNat hiLt).1
      have hEffBnd := (hOk.2.2.2.2.2 i.toNat hiLt).2
      have hEffDR : minkpInI64Range effPl.d := by
        dsimp only [effPl, curPl] at hEffBnd ⊢
        rcases hEffBnd with ⟨_, _, _, _, _, _, d1, d2, _⟩
        unfold minkpInI64Range bsp3dPlaneDBound at *; omega
      let nd := minkpInternalNode effPl (i.toNat + 1) (planes.length + 1)
      have hTakeLen : (internals.take i.toNat).length = i.toNat :=
        List.length_take_of_le (by omega)
      have hStep := minkpNodeSlots_append_one (base := dstPtr) (xs := internals.take i.toNat)
        (rem := cap - i.toNat) (by omega) nd
        (by
          dsimp only [nd, effPl, minkpInternalNode, minkpMaskedPlane, minkpOffsetPlane]
          split <;> exact haR)
        (by
          dsimp only [nd, effPl, minkpInternalNode, minkpMaskedPlane, minkpOffsetPlane]
          split <;> exact hbR)
        (by
          dsimp only [nd, effPl, minkpInternalNode, minkpMaskedPlane, minkpOffsetPlane]
          split <;> exact hcR)
        hEffDR (by simp [nd, minkpInternalNode]) (by simp [nd, minkpInternalNode])
        (by simp [nd, minkpInternalNode]; omega) (by simp [nd, minkpInternalNode]; omega)
        (by rw [hTakeLen]; fperm hInv2)
      rw [hTakeLen, ← bv64_mul64_mp dstPtr i] at hStep
      obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hNext⟩ := hStep
      have hNdA : nd.a = curPl.a := by
        dsimp only [nd, effPl, minkpInternalNode, minkpMaskedPlane, minkpOffsetPlane]; split <;> rfl
      have hNdB : nd.b = curPl.b := by
        dsimp only [nd, effPl, minkpInternalNode, minkpMaskedPlane, minkpOffsetPlane]; split <;> rfl
      have hNdC : nd.c = curPl.c := by
        dsimp only [nd, effPl, minkpInternalNode, minkpMaskedPlane, minkpOffsetPlane]; split <;> rfl
      have hCnEq : i + (1 : BitVec 64) = BitVec.ofNat 64 (i.toNat + 1) :=
        BitVec.eq_of_toNat_eq (by rw [hi1Nat, bv64_ofNat_toNat_mp (by omega)])
      have hCpEq : BitVec.ofNat 64 planes.length + (1 : BitVec 64) =
          BitVec.ofNat 64 (planes.length + 1) :=
        BitVec.eq_of_toNat_eq (by rw [hOutLeafToN, bv64_ofNat_toNat_mp (by omega)])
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
          · ftactic => omega
          ftactic =>
          have hI1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := hi1Nat
          refine ⟨by omega, ?_⟩
          rw [hI1, minkp_erode_internals_take_succ planes rBv.toInt mkBv.toNat omBv.toNat hiLt,
              show cap - (i.toNat + 1) = cap - i.toNat - 1 by omega]
          rw [show BitVec.ofNat 64 nd.childPos =
            BitVec.ofNat 64 (planes.length + 1) from rfl] at hNext
          fperm hNext
        · intro Jd hJd
          sym =>
          fsteps_nogrp
          · ftactic =>
              have hClosed : minkpIsOpenFace omBv.toNat i.toNat = false :=
                minkp_open_false_of_ite_eq0 (by assumption)
              apply wp_call_of_spec; apply hSup;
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
        · ftactic => exact ⟨rfl, bv64_open_mask_bit_mp omBv i (by omega)⟩
        · ftactic => refine ⟨rfl, ?_⟩; unfold minkpIsOpenFace; simp [show ¬ i.toNat < 64 by omega]
  ftactic =>
  have hiEnd : i.toNat = planes.length := by omega
  rw [hiEnd] at hInv2
  rw [show internals.take planes.length = internals by rw [← hIntLen, List.take_length]] at hInv2
  have hStepIn := minkpNodeSlots_append_leafIn (base := dstPtr) (xs := internals)
    (rem := cap - planes.length) (by omega) (by rw [hIntLen]; fperm hInv2)
  rw [hIntLen] at hStepIn
  have hPtrN : dstPtr + BitVec.ofNat 64 planes.length * (64 : BitVec 64) =
      dstPtr + BitVec.ofNat 64 (64 * planes.length) := by rw [bv64_mul64_mp, hLen64]
  rw [← hPtrN] at hStepIn
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hmIn⟩ := hStepIn
  have hInLen : (internals ++ [minkpLeafIn]).length = planes.length + 1 := by simp [hIntLen]
  have hStepOut := minkpNodeSlots_append_leafOut (base := dstPtr) (xs := internals ++ [minkpLeafIn])
    (rem := cap - planes.length - 1) (by omega) (by rw [hInLen]; fperm hmIn)
  rw [hInLen] at hStepOut
  have hPtrN1 : dstPtr + (BitVec.ofNat 64 planes.length + (1 : BitVec 64)) * (64 : BitVec 64) =
      dstPtr + BitVec.ofNat 64 (64 * (planes.length + 1)) := by rw [bv64_mul64_mp, hOutLeafToN]
  rw [← hPtrN1] at hStepOut
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hmOut⟩ := hStepOut
  have hTotEq : BitVec.ofNat 64 planes.length + (2 : BitVec 64) =
      BitVec.ofNat 64 (planes.length + 2) :=
    BitVec.eq_of_toNat_eq (by rw [hTotToN, bv64_ofNat_toNat_mp (by omega)])
  obtain ⟨okCnt, hmFin⟩ := minkpBufAt_store_count_rhs (planes.length + 2) (by omega) hmOut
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
  rw [hBuildEq, show cap - planes.length - 1 - 1 = cap - (planes.length + 2) by omega] at hmFin
  fperm hmFin

/-! ## 8. `brep_minkp_check_axis_dilate_wp`, `brep_minkp_write_axis_slab_wp`, &
  `brep_minkp_produce_dilate_box_bsp_wp` -/

private theorem bv64_sub_coord_toNat_mp (x y : BitVec 64) :
    (2 ^ 64 - y.toNat + x.toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 =
      ((BitVec.ofInt 64 (x.toInt - y.toInt)).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 :=
        by
  have hEq : x - y = BitVec.ofInt 64 (x.toInt - y.toInt) := by
    rw [← bv64_ofInt_sub_mp, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  rw [← hEq, BitVec.toNat_sub]; have := y.isLt; have := x.isLt; omega

private theorem bv64_add_coord_toNat_mp (x y : BitVec 64) :
    (x.toNat + y.toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 =
      ((BitVec.ofInt 64 (x.toInt + y.toInt)).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 :=
        by
  have hEq : x + y = BitVec.ofInt 64 (x.toInt + y.toInt) := by
    rw [← bv64_ofInt_add_mp, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  rw [← hEq, BitVec.toNat_add]; have := y.isLt; have := x.isLt; omega

public theorem brep_minkp_check_axis_dilate_wp (Γ : Env) :
    ∀ xs m Q X, brepMinkpCheckAxisDilateSpec xs m Q X →
      Func.wp Γ brep_minkp_check_axis_dilate.body xs m Q X := by
  dsimp [brep_minkp_check_axis_dilate]
  rintro ⟨loBv, hiBv, rBv, ⟨⟩⟩ m Q X ⟨hrOk, hQ⟩
  let P := -bsp3dCoordBound ≤ loBv.toInt ∧ loBv.toInt ≤ bsp3dCoordBound ∧
    -bsp3dCoordBound ≤ hiBv.toInt ∧ hiBv.toInt ≤ bsp3dCoordBound ∧ loBv.toInt < hiBv.toInt ∧
    -bsp3dCoordBound ≤ loBv.toInt - rBv.toInt ∧ loBv.toInt - rBv.toInt ≤ bsp3dCoordBound ∧
    -bsp3dCoordBound ≤ hiBv.toInt + rBv.toInt ∧ hiBv.toInt + rBv.toInt ≤ bsp3dCoordBound
  have hFail6 : ¬ P → Q (6#64, ()) m := fun hN => hQ 6#64 (Or.inr rfl) (fail6_iff_mp hN)
  have hOkRet : P → Q (1#64, ()) m := fun hP => hQ 1#64 (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩
  clear hQ
  unfold Func.wp brep_minkp_check_axis_dilate_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply hFail6
        have hloEq : loBv.toNat = (BitVec.ofInt 64 loBv.toInt).toNat := by rw [BitVec.ofInt_toInt]
        have h := bv64_coord_fail_mp (bv64_toInt_inRange_mp loBv) (by rw [← hloEq]; assumption)
        intro hp; exact h ⟨hp.1, hp.2.1⟩
    · ftactic =>
        apply hFail6
        have hhiEq : hiBv.toNat = (BitVec.ofInt 64 hiBv.toInt).toNat := by rw [BitVec.ofInt_toInt]
        have h := bv64_coord_fail_mp (bv64_toInt_inRange_mp hiBv) (by rw [← hhiEq]; assumption)
        intro hp; exact h ⟨hp.2.2.1, hp.2.2.2.1⟩
    · ftactic =>
        apply hFail6
        have h := bv64_sle_true_iff_mp.mp (by assumption : hiBv.sle loBv = true)
        intro hp; have := hp.2.2.2.2.1; omega
    · ftactic =>
        apply hFail6; intro hp
        have hrOk' : 1 ≤ rBv.toInt ∧ rBv.toInt ≤ 262144 := by
          unfold minkpValidRadius minkpCoordBound bsp3dCoordBound at hrOk; exact hrOk
        have hR : minkpInI64Range (loBv.toInt - rBv.toInt) := by
          have := hp.1; have := hp.2.1; unfold minkpInI64Range bsp3dCoordBound at *; omega
        have h := bv64_coord_fail_mp hR (by rw [← bv64_sub_coord_toNat_mp]; assumption)
        exact h ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩
    · ftactic =>
        apply hFail6; intro hp
        have hrOk' : 1 ≤ rBv.toInt ∧ rBv.toInt ≤ 262144 := by
          unfold minkpValidRadius minkpCoordBound bsp3dCoordBound at hrOk; exact hrOk
        have hR : minkpInI64Range (hiBv.toInt + rBv.toInt) := by
          have := hp.2.2.1; have := hp.2.2.2.1; unfold minkpInI64Range bsp3dCoordBound at *; omega
        have h := bv64_coord_fail_mp hR (by rw [← bv64_add_coord_toNat_mp]; assumption)
        exact h ⟨hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩
    · ftactic =>
        rename_i hlo hhi hcmp hdlo
        have hloEq : loBv.toNat = (BitVec.ofInt 64 loBv.toInt).toNat := by rw [BitVec.ofInt_toInt]
        have hhiEq : hiBv.toNat = (BitVec.ofInt 64 hiBv.toInt).toNat := by rw [BitVec.ofInt_toInt]
        have hrOk' : 1 ≤ rBv.toInt ∧ rBv.toInt ≤ 262144 := by
          unfold minkpValidRadius minkpCoordBound bsp3dCoordBound at hrOk; exact hrOk
        rw [hloEq] at hlo; rw [hhiEq] at hhi; rw [bv64_sub_coord_toNat_mp] at hdlo
        have hloB := bv64_coord_ok_mp (bv64_toInt_inRange_mp loBv) hlo
        have hhiB := bv64_coord_ok_mp (bv64_toInt_inRange_mp hiBv) hhi
        have hlt : loBv.toInt < hiBv.toInt := bv64_sle_false_iff_mp.mp hcmp
        have hdloR : minkpInI64Range (loBv.toInt - rBv.toInt) := by
          unfold minkpInI64Range bsp3dCoordBound at *; omega
        have hdhiR : minkpInI64Range (hiBv.toInt + rBv.toInt) := by
          unfold minkpInI64Range bsp3dCoordBound at *; omega
        have hdloB := bv64_coord_ok_mp hdloR hdlo
        have hdhiB := bv64_coord_ok_mp hdhiR (by rw [← bv64_add_coord_toNat_mp]; assumption)
        exact hOkRet ⟨hloB.1, hloB.2, hhiB.1, hhiB.2, hlt, hdloB.1, hdloB.2, hdhiB.1, hdhiB.2⟩

public theorem brep_minkp_write_axis_slab_wp (Γ : Env) :
    ∀ xs m Q X, brepMinkpWriteAxisSlabSpec xs m Q X →
      Func.wp Γ brep_minkp_write_axis_slab.body xs m Q X := by
  dsimp [brep_minkp_write_axis_slab]
  rintro ⟨dstPtr, idxBv, axisBv, loBv, hiBv, ⟨⟩⟩ m Q X
    ⟨R, hIdxLe, hAxLe, hLo1, hLo2, hHi1, hHi2, hm0, hQ⟩
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h0R : minkpInI64Range 0 := by unfold minkpInI64Range; omega
  have h1R : minkpInI64Range 1 := by unfold minkpInI64Range; omega
  have hNeg1R : minkpInI64Range (-1) := by unfold minkpInI64Range; omega
  have hLoR : minkpInI64Range loBv.toInt := bv64_toInt_inRange_mp loBv
  have hNHiR : minkpInI64Range (-hiBv.toInt) := by
    unfold minkpInI64Range minkpCoordBound bsp3dCoordBound at *; omega
  let na : Int := if axisBv.toNat == 0 then 1 else 0
  let nb : Int := if axisBv.toNat == 1 then 1 else 0
  let nc : Int := if axisBv.toNat == 2 then 1 else 0
  have hNaR : minkpInI64Range na := by dsimp only [na]; split <;> assumption
  have hNbR : minkpInI64Range nb := by dsimp only [nb]; split <;> assumption
  have hNcR : minkpInI64Range nc := by dsimp only [nc]; split <;> assumption
  have hNNaR : minkpInI64Range (-na) := by dsimp only [na]; split <;> assumption
  have hNNbR : minkpInI64Range (-nb) := by dsimp only [nb]; split <;> assumption
  have hNNcR : minkpInI64Range (-nc) := by dsimp only [nc]; split <;> assumption
  let n0 := minkpInternalNode ⟨-na, -nb, -nc, loBv.toInt⟩ (idxBv.toNat + 1) 7
  let n1 := minkpInternalNode ⟨na, nb, nc, -hiBv.toInt⟩ (idxBv.toNat + 2) 7
  unfold Func.wp brep_minkp_write_axis_slab_body
  sym =>
    fsteps_nogrp; ftactic =>
      apply wp_join_group (ts := [i64, i64, i64])
        (P := fun (va, vb, vc, ()) m1 =>
          m = m1 ∧ va = BitVec.ofInt 64 na ∧ vb = BitVec.ofInt 64 nb ∧ vc = BitVec.ofInt 64 nc)
      · rintro _Jax ⟨va, vb, vc, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl, rfl⟩
        have hIdx1N : (idxBv + (1 : BitVec 64)).toNat = idxBv.toNat + 1 :=
          bv64_add1_toNat_mp (x := idxBv) (by omega)
        have hIdx1Eq : idxBv + (1 : BitVec 64) = BitVec.ofNat 64 (idxBv.toNat + 1) :=
          BitVec.eq_of_toNat_eq (by rw [hIdx1N, bv64_ofNat_toNat_mp (by omega)])
        have hIdx2Eq : BitVec.ofNat 64 (idxBv.toNat + 1) + (1 : BitVec 64) =
          BitVec.ofNat 64 (idxBv.toNat + 2) :=
          BitVec.eq_of_toNat_eq
            (by rw [bv64_add1_toNat_mp (by rw [bv64_ofNat_toNat_mp (by omega)]; omega),
            bv64_ofNat_toNat_mp (by omega), bv64_ofNat_toNat_mp (by omega)])
        let base := dstPtr + BitVec.ofNat 64 (64 * idxBv.toNat)
        have hPtr0 : dstPtr + idxBv * (64 : BitVec 64) = base := bv64_mul64_mp dstPtr idxBv
        have hPtr1 : dstPtr + BitVec.ofNat 64 (idxBv.toNat + 1) * (64 : BitVec 64) =
          base + BitVec.ofNat 64 (64 * 1) := by
          dsimp only [base]; rw [bv64_mul64_mp, bv64_ofNat_toNat_mp (by omega), BitVec.add_assoc];
            congr 1; wnf_omega
        have hS0 := minkpNodeSlots_append_one (base := base) (xs := []) (rem := 2) (by omega)
          n0 hNNaR hNNbR hNNcR hLoR (by simp [n0, minkpInternalNode])
            (by simp [n0, minkpInternalNode])
          (by simp [n0, minkpInternalNode]; omega)
          (by simp [n0, minkpInternalNode]) (by simp [MinkpNodeArrayAt]; fperm hm0)
        simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, List.nil_append] at hS0
        obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, hm1⟩ := hS0
        have hS1 := minkpNodeSlots_append_one (base := base) (xs := [n0]) (rem := 1) (by omega)
          n1 hNaR hNbR hNcR hNHiR (by simp [n1, minkpInternalNode])
            (by simp [n1, minkpInternalNode])
          (by simp [n1, minkpInternalNode]; omega) (by simp [n1, minkpInternalNode])
          (by simp only [List.length_singleton]; fperm hm1)
        simp only [List.length_singleton, Nat.sub_self, MinkpNodeSlots] at hS1
        obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hm2⟩ := hS1
        sym =>
          fsteps_nogrp; ftactic =>
            have hSubA : (0 : BitVec 64) - BitVec.ofInt 64 na = BitVec.ofInt 64 (-na) :=
              bv64_zero_sub_ofInt_mp na
            have hSubB : (0 : BitVec 64) - BitVec.ofInt 64 nb = BitVec.ofInt 64 (-nb) :=
              bv64_zero_sub_ofInt_mp nb
            have hSubC : (0 : BitVec 64) - BitVec.ofInt 64 nc = BitVec.ofInt 64 (-nc) :=
              bv64_zero_sub_ofInt_mp nc
            have hSubH : (0 : BitVec 64) - hiBv = BitVec.ofInt 64 (-hiBv.toInt) := by
              rw [← bv64_zero_sub_ofInt_mp hiBv.toInt, BitVec.ofInt_toInt]
            have hLoEq : loBv = BitVec.ofInt 64 loBv.toInt := (BitVec.ofInt_toInt).symm
            sym =>
              ftactic => rw [hSubA, hPtr0]; apply wp_store64_mp a0
              fsteps_nogrp; ftactic => rw [hSubB, hPtr0]; apply wp_store64_mp a1
              fsteps_nogrp; ftactic => rw [hSubC, hPtr0]; apply wp_store64_mp a2
              fsteps_nogrp; ftactic => rw [hLoEq, hPtr0]; apply wp_store64_mp a3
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
              have hA0 : axisBv.toNat = 0 := by
                have h := congrArg BitVec.toNat (by assumption : axisBv = 0); rwa [h0N] at h
              refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [na, nb, nc, hA0]
          · ftactic =>
              have hA1 : axisBv.toNat = 1 := by
                have h := congrArg BitVec.toNat (by assumption : axisBv = 1); rwa [h1N] at h
              refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [na, nb, nc, hA1]
          · ftactic =>
              have hNe0 : axisBv.toNat ≠ 0 :=
                fun h => (by assumption : axisBv ≠ 0) (BitVec.eq_of_toNat_eq (by rw [h, h0N]))
              have hNe1 : axisBv.toNat ≠ 1 :=
                fun h => (by assumption : axisBv ≠ 1) (BitVec.eq_of_toNat_eq (by rw [h, h1N]))
              have hA2 : axisBv.toNat = 2 := by omega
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
