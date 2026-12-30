/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelFillet
public import LeanQbe.T.Examples.BRep.Spec.VKernelFillet
public import LeanQbe.T.Examples.BRep.Proofs.VKernelFilletCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelFilletV2Math
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Tier-1 Full Functional WP Proofs for Track B V2 (`VKernelFilletV2Wp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `0` frame drops, `100% #assert_std3`) WP proofs for all `7` new
pure-GPR C0 functions in `BRep/Src/VKernelFillet.lean`:
1. `vkFillet_check_qnorm_wp`
2. `vkFillet_check_frame_wp`
3. `vkFillet_chamfer_dihedral_plane_wp`
4. `vkFillet_chamfer_cyl_countersink_wp`
5. `vkFillet_blend_dihedral_cyl_wp`
6. `vkFillet_blend_plane_cyl_torus_wp`
7. `vkFillet_blend_corner_sphere_general_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelFillet
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Shared V2 Frame, BitVec, & Sign Helpers -/

private theorem fail3_iff {P : Prop} (hN : ¬ P) : (3#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩

private theorem wp_store64_val {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} (v' : BitVec 64) {k : Expr Val Cont rs}
    (hv : v = v') (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v')) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := hv ▸ ⟨hok, hk⟩

private theorem slt_lo_contra (lo : BitVec 64) {v : Int} (hv : vkFilletInI64Range v)
    (h : (BitVec.ofInt 64 v).slt lo = true) (hle : lo.toInt ≤ v) : False :=
  Int.not_lt.mpr (by rwa [vkFillet_bv64_ofInt_toInt hv]) (vkFillet_bv64_slt_true.mp h)

private theorem slt_hi_contra (hi : BitVec 64) {v : Int} (hv : vkFilletInI64Range v)
    (h : hi.slt (BitVec.ofInt 64 v) = true) (hle : v ≤ hi.toInt) : False :=
  Int.not_lt.mpr (by rwa [vkFillet_bv64_ofInt_toInt hv]) (vkFillet_bv64_slt_true.mp h)

private theorem slt_lo_ok (lo : BitVec 64) {v : Int} (hv : vkFilletInI64Range v)
    (h : (BitVec.ofInt 64 v).slt lo = false) : lo.toInt ≤ v := by
  have := vkFillet_bv64_slt_false.mp h; rwa [vkFillet_bv64_ofInt_toInt hv] at this

private theorem slt_hi_ok (hi : BitVec 64) {v : Int} (hv : vkFilletInI64Range v)
    (h : hi.slt (BitVec.ofInt 64 v) = false) : v ≤ hi.toInt := by
  have := vkFillet_bv64_slt_false.mp h; rwa [vkFillet_bv64_ofInt_toInt hv] at this

private theorem sign_of_shift_ne0 {v : Int} (hv : vkFilletInI64Range v)
    (hsh : ¬ BitVec.toNat (BitVec.ofNat 64 2) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 1)) % 2 ^ 64)
    (hne : BitVec.ofInt 64 v ≠ 0#64) : vkFilletValidSign v := by
  have hb := vkFillet_bv64_shift_ok hv (B := 1) (by decide) hsh
  have hvNe : v ≠ 0 := fun h0 => hne (by rw [h0]; rfl)
  unfold vkFilletValidSign; omega

private theorem sign_shift_fail {v : Int} (hv : vkFilletInI64Range v)
    (hsh : BitVec.toNat (BitVec.ofNat 64 2) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 1)) % 2 ^ 64)
    (hs : vkFilletValidSign v) : False :=
  vkFillet_bv64_shift_fail hv (B := 1) (by decide) hsh (by rcases hs with rfl | rfl <;> omega)

private theorem sign_zero_fail {v : Int} (hv : vkFilletInI64Range v)
    (hz : BitVec.ofInt 64 v = 0#64) (hs : vkFilletValidSign v) : False := by
  have h0 : v = 0 := (vkFillet_bv64_ofInt_eq_iff hv ⟨by decide, by decide⟩).mp hz
  rcases hs with h1 | h1 <;> omega

private theorem frameRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {fr : VkFilletFrameModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkFilletFrameRoAt p fr mR) :
    VkFilletFrameRoAt p fr m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨hs, h0, h1, h2, h3, h4, h5, h6, h7, h8,
    ls, l0, l1, l2, l3, l4, l5, l6, l7, l8⟩
  exact ⟨hs, h0, h1, h2, h3, h4, h5, h6, h7, h8,
    loadVal_frame hEq ls, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6,
    loadVal_frame hEq l7, loadVal_frame hEq l8⟩

private theorem chamferInRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {inp : VkFilletDihedralChamferInModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkFilletDihedralChamferInRoAt p inp mR) :
    VkFilletDihedralChamferInRoAt p inp m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
    loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14, loadVal_frame hEq l15⟩

private theorem csinkInRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {inp : VkFilletCountersinkInModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkFilletCountersinkInRoAt p inp mR) :
    VkFilletCountersinkInRoAt p inp m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
    loadVal_frame hEq l12, loadVal_frame hEq l13⟩

private theorem dcylInRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {inp : VkFilletDihedralCylInModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkFilletDihedralCylInRoAt p inp mR) :
    VkFilletDihedralCylInRoAt p inp m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
    loadVal_frame hEq l12, loadVal_frame hEq l13⟩

private theorem pctorInRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {inp : VkFilletPlaneCylTorusInModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkFilletPlaneCylTorusInRoAt p inp mR) :
    VkFilletPlaneCylTorusInRoAt p inp m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
    loadVal_frame hEq l12⟩

private theorem csphInRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {inp : VkFilletCornerSphereInModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkFilletCornerSphereInRoAt p inp mR) :
    VkFilletCornerSphereInRoAt p inp m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
    loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14, loadVal_frame hEq l15,
    loadVal_frame hEq l16, loadVal_frame hEq l17⟩

private theorem crossSq_in_i64_of_qnorms {n1x n1y n1z s1 n2x n2y n2z s2 q : Int}
    (hq1 : VkFilletQNormValid n1x n1y n1z s1 q) (hq2 : VkFilletQNormValid n2x n2y n2z s2 q) :
    vkFilletInI64Range
      ((n1y * n2z - n1z * n2y) * (n1y * n2z - n1z * n2y) +
       (n1z * n2x - n1x * n2z) * (n1z * n2x - n1x * n2z) +
       (n1x * n2y - n1y * n2x) * (n1x * n2y - n1y * n2x)) := by
  rcases hq1 with ⟨h1x1, h1x2, h1y1, h1y2, h1z1, h1z2, _, _, _, _, _⟩
  rcases hq2 with ⟨h2x1, h2x2, h2y1, h2y2, h2z1, h2z2, _, _, _, _, _⟩
  unfold vkFilletNormBound at *
  have hab : ∀ a b : Int, -128 ≤ a → a ≤ 128 → -128 ≤ b → b ≤ 128 →
      -16384 ≤ a * b ∧ a * b ≤ 16384 := fun a b ha1 ha2 hb1 hb2 => by
    have h1 := Int.mul_nonneg (show 0 ≤ 128 - a by omega) (show 0 ≤ 128 - b by omega)
    have h2 := Int.mul_nonneg (show 0 ≤ 128 + a by omega) (show 0 ≤ 128 + b by omega)
    have h3 := Int.mul_nonneg (show 0 ≤ 128 - a by omega) (show 0 ≤ 128 + b by omega)
    have h4 := Int.mul_nonneg (show 0 ≤ 128 + a by omega) (show 0 ≤ 128 - b by omega)
    constructor <;> grind
  have hsq : ∀ a : Int, -32768 ≤ a → a ≤ 32768 → 0 ≤ a * a ∧ a * a ≤ 1073741824 :=
    fun a ha1 ha2 => by
    have h1 := Int.mul_nonneg (show 0 ≤ 32768 - a by omega) (show 0 ≤ 32768 + a by omega)
    have h2 : 0 ≤ a * a := by
      rcases Int.le_total 0 a with h | h
      · exact Int.mul_nonneg h h
      · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h); grind
    grind
  have := hab n1y n2z h1y1 h1y2 h2z1 h2z2; have := hab n1z n2y h1z1 h1z2 h2y1 h2y2
  have := hab n1z n2x h1z1 h1z2 h2x1 h2x2; have := hab n1x n2z h1x1 h1x2 h2z1 h2z2
  have := hab n1x n2y h1x1 h1x2 h2y1 h2y2; have := hab n1y n2x h1y1 h1y2 h2x1 h2x2
  have := hsq (n1y * n2z - n1z * n2y) (by omega) (by omega)
  have := hsq (n1z * n2x - n1x * n2z) (by omega) (by omega)
  have := hsq (n1x * n2y - n1y * n2x) (by omega) (by omega)
  unfold vkFilletInI64Range; omega

private theorem det3_in_i64_of_qnorms {inp : VkFilletCornerSphereInModel}
    (hq1 : VkFilletQNormValid inp.n1x inp.n1y inp.n1z inp.s1 inp.normQ)
    (hq2 : VkFilletQNormValid inp.n2x inp.n2y inp.n2z inp.s2 inp.normQ)
    (hq3 : VkFilletQNormValid inp.n3x inp.n3y inp.n3z inp.s3 inp.normQ) :
    vkFilletInI64Range (vkFilletCornerSphereDet inp) := by
  rcases hq1 with ⟨h1x1, h1x2, h1y1, h1y2, h1z1, h1z2, _, _, _, _, _⟩
  rcases hq2 with ⟨h2x1, h2x2, h2y1, h2y2, h2z1, h2z2, _, _, _, _, _⟩
  rcases hq3 with ⟨h3x1, h3x2, h3y1, h3y2, h3z1, h3z2, _, _, _, _, _⟩
  unfold vkFilletNormBound at *
  have hmul : ∀ a b A B : Int, -A ≤ a → a ≤ A → -B ≤ b → b ≤ B →
      -(A * B) ≤ a * b ∧ a * b ≤ A * B := fun a b A B ha1 ha2 hb1 hb2 => by
    have h1 := Int.mul_nonneg (show 0 ≤ A - a by omega) (show 0 ≤ B - b by omega)
    have h2 := Int.mul_nonneg (show 0 ≤ A + a by omega) (show 0 ≤ B + b by omega)
    have h3 := Int.mul_nonneg (show 0 ≤ A - a by omega) (show 0 ≤ B + b by omega)
    have h4 := Int.mul_nonneg (show 0 ≤ A + a by omega) (show 0 ≤ B - b by omega)
    constructor <;> grind
  have := hmul inp.n2y inp.n3z 128 128 h2y1 h2y2 h3z1 h3z2
  have := hmul inp.n2z inp.n3y 128 128 h2z1 h2z2 h3y1 h3y2
  have := hmul inp.n2z inp.n3x 128 128 h2z1 h2z2 h3x1 h3x2
  have := hmul inp.n2x inp.n3z 128 128 h2x1 h2x2 h3z1 h3z2
  have := hmul inp.n2x inp.n3y 128 128 h2x1 h2x2 h3y1 h3y2
  have := hmul inp.n2y inp.n3x 128 128 h2y1 h2y2 h3x1 h3x2
  have :=
    hmul inp.n1x (inp.n2y * inp.n3z - inp.n2z * inp.n3y) 128 32768 h1x1 h1x2 (by omega) (by omega)
  have :=
    hmul inp.n1y (inp.n2z * inp.n3x - inp.n2x * inp.n3z) 128 32768 h1y1 h1y2 (by omega) (by omega)
  have :=
    hmul inp.n1z (inp.n2x * inp.n3y - inp.n2y * inp.n3x) 128 32768 h1z1 h1z2 (by omega) (by omega)
  unfold vkFilletInI64Range vkFilletCornerSphereDet; omega

private theorem dotW_in_i64 {wpx wpy wpz wx wy wz : Int}
    (h1 : -128 ≤ wpx ∧ wpx ≤ 128) (h2 : -128 ≤ wpy ∧ wpy ≤ 128) (h3 : -128 ≤ wpz ∧ wpz ≤ 128)
    (h4 : -128 ≤ wx ∧ wx ≤ 128) (h5 : -128 ≤ wy ∧ wy ≤ 128) (h6 : -128 ≤ wz ∧ wz ≤ 128) :
    vkFilletInI64Range (wpx * wx + wpy * wy + wpz * wz) := by
  have hab : ∀ a b : Int, -128 ≤ a → a ≤ 128 → -128 ≤ b → b ≤ 128 →
      -16384 ≤ a * b ∧ a * b ≤ 16384 := fun a b ha1 ha2 hb1 hb2 => by
    have c1 := Int.mul_nonneg (show 0 ≤ 128 - a by omega) (show 0 ≤ 128 - b by omega)
    have c2 := Int.mul_nonneg (show 0 ≤ 128 + a by omega) (show 0 ≤ 128 + b by omega)
    have c3 := Int.mul_nonneg (show 0 ≤ 128 - a by omega) (show 0 ≤ 128 + b by omega)
    have c4 := Int.mul_nonneg (show 0 ≤ 128 + a by omega) (show 0 ≤ 128 - b by omega)
    constructor <;> grind
  have := hab wpx wx h1.1 h1.2 h4.1 h4.2
  have := hab wpy wy h2.1 h2.2 h5.1 h5.2
  have := hab wpz wz h3.1 h3.2 h6.1 h6.2
  unfold vkFilletInI64Range; omega

/-! ## 2. Function 21: `vkFillet_check_qnorm_wp` -/

public theorem vkFillet_check_qnorm_wp (Γ : Env) :
    ∀ xs m Q X, vkFilletCheckQNormSpec xs m Q X →
      Func.wp Γ brep_vkfillet_check_qnorm.body xs m Q X := by
  dsimp only [brep_vkfillet_check_qnorm]
  rintro ⟨nxBv, nyBv, nzBv, sBv, qBv, ⟨⟩⟩ m Q X hQ
  let nx := nxBv.toInt; let ny := nyBv.toInt; let nz := nzBv.toInt
  let s := sBv.toInt; let q := qBv.toInt
  have hnxR := vkFillet_bv64_toInt_inRange nxBv
  have hnyR := vkFillet_bv64_toInt_inRange nyBv
  have hnzR := vkFillet_bv64_toInt_inRange nzBv
  have hsR := vkFillet_bv64_toInt_inRange sBv
  have hqR := vkFillet_bv64_toInt_inRange qBv
  have hnxE : nxBv = BitVec.ofInt 64 nx := (BitVec.ofInt_toInt (x := nxBv)).symm
  have hnyE : nyBv = BitVec.ofInt 64 ny := (BitVec.ofInt_toInt (x := nyBv)).symm
  have hnzE : nzBv = BitVec.ofInt 64 nz := (BitVec.ofInt_toInt (x := nzBv)).symm
  have hsE : sBv = BitVec.ofInt 64 s := (BitVec.ofInt_toInt (x := sBv)).symm
  have hqE : qBv = BitVec.ofInt 64 q := (BitVec.ofInt_toInt (x := qBv)).symm
  let P := VkFilletQNormValid nx ny nz s q
  have hFail : ¬ P → Q (6#64, ()) m := fun hN => hQ 6#64 (Or.inr rfl) (vkFillet_fail6_iff hN)
  have hOk : P → Q (1#64, ()) m := fun hV => hQ 1#64 (Or.inl rfl) ⟨fun _ => hV, fun _ => rfl⟩
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_check_qnorm_body]
  rw [hnxE, hnyE, hnzE, hsE, hqE]
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hnxR (B := 128) (by decide) (by assumption) ⟨h.1, h.2.1⟩
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hnyR (B := 128) (by decide) (by assumption) ⟨h.2.2.1, h.2.2.2.1⟩
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hnzR (B := 128) (by decide) (by assumption)
          ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · ftactic =>
      exact hFail fun h => slt_lo_contra 1#64 hsR (by assumption) h.2.2.2.2.2.2.1
  · ftactic =>
      exact hFail fun h => slt_hi_contra 128#64 hsR (by assumption) h.2.2.2.2.2.2.2.1
  · ftactic =>
      exact hFail fun h => slt_lo_contra 1#64 hqR (by assumption) h.2.2.2.2.2.2.2.2.1
  · ftactic =>
      exact hFail fun h => slt_hi_contra 16#64 hqR (by assumption) h.2.2.2.2.2.2.2.2.2.1
  · ftactic =>
      exact hFail fun h => hc (by
        simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add, h.2.2.2.2.2.2.2.2.2.2])
  ftactic =>
  rename_i hgx hgy hgz hsl hsh hql hqh
  have hxB := vkFillet_bv64_shift_ok hnxR (B := 128) (by decide) hgx
  have hyB := vkFillet_bv64_shift_ok hnyR (B := 128) (by decide) hgy
  have hzB := vkFillet_bv64_shift_ok hnzR (B := 128) (by decide) hgz
  have hsLo := slt_lo_ok 1#64 hsR hsl
  have hsHi := slt_hi_ok 128#64 hsR hsh
  have hqLo := slt_lo_ok 1#64 hqR hql
  have hqHi := slt_hi_ok 16#64 hqR hqh
  have hBnd := vkFillet_qnorm_in_i64 hxB hyB hzB ⟨hsLo, hsHi⟩ ⟨hqLo, hqHi⟩
  have hEq : nx * nx + ny * ny + nz * nz = q * s * s := by
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add] at hc
    rcases hBnd with ⟨hb1, hb2, hb3, hb4⟩
    dsimp only [nx, ny, nz, s, q] at hb1 hb2 hb3 hb4 ⊢
    exact (vkFillet_bv64_ofInt_eq_iff (a := nxBv.toInt * nxBv.toInt + nyBv.toInt * nyBv.toInt +
      nzBv.toInt * nzBv.toInt) (b := qBv.toInt * sBv.toInt * sBv.toInt)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp hc
  exact hOk ⟨hxB.1, hxB.2, hyB.1, hyB.2, hzB.1, hzB.2, hsLo, hsHi, hqLo, hqHi, hEq⟩

/-! ## 3. Function 22: `vkFillet_check_frame_wp` -/

public theorem vkFillet_check_frame_wp (Γ : Env) :
    ∀ xs m Q X, vkFilletCheckFrameSpec xs m Q X →
      Func.wp Γ brep_vkfillet_check_frame.body xs m Q X := by
  dsimp only [brep_vkfillet_check_frame]
  rintro ⟨frPtr, ⟨⟩⟩ m Q X ⟨fr, ⟨hsc64, huxR, huyR, huzR, hvxR, hvyR, hvzR, hwxR, hwyR, hwzR,
    lsc, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz⟩, hQ⟩
  have hFail : ¬ fr.Valid → Q (6#64, ()) m := fun hN => hQ 6#64 (Or.inr rfl) (vkFillet_fail6_iff hN)
  have hOk : fr.Valid → Q (1#64, ()) m := fun hV => hQ 1#64 (Or.inl rfl) ⟨fun _ => hV, fun _ => rfl⟩
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_check_frame_body]
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lsc
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lux
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 luy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 luz
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lvx
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lvy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lvz
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lwx
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lwy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lwz
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => by
        have hlt : fr.frameScale < 1 := by
          have : fr.frameScale % 2 ^ 64 < 1 := by assumption
          rwa [Nat.mod_eq_of_lt hsc64] at this
        have := h.1; omega
  · ftactic =>
      exact hFail fun h => by
        have hgt : 128 < fr.frameScale := by
          have : 128 < fr.frameScale % 2 ^ 64 := by assumption
          rwa [Nat.mod_eq_of_lt hsc64] at this
        have := h.2.1; omega
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail huxR (B := 128) (by decide) (by assumption) ⟨h.2.2.1, h.2.2.2.1⟩
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail huyR (B := 128) (by decide) (by assumption)
          ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail huzR (B := 128) (by decide) (by assumption)
          ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hvxR (B := 128) (by decide) (by assumption)
          ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hvyR (B := 128) (by decide) (by assumption)
          ⟨h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hvzR (B := 128) (by decide) (by assumption)
          ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hwxR (B := 128) (by decide) (by assumption)
          ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hwyR (B := 128) (by decide) (by assumption)
          ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hwzR (B := 128) (by decide) (by assumption)
          ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · ftactic =>
      exact hFail fun h => hc (by
        have hscE : BitVec.ofNat 64 fr.frameScale = BitVec.ofInt 64 (fr.frameScale : Int) := rfl
        rw [hscE]; simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]
        exact congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hFail fun h => hc (by
        have hscE : BitVec.ofNat 64 fr.frameScale = BitVec.ofInt 64 (fr.frameScale : Int) := rfl
        rw [hscE]; simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]
        exact congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hFail fun h => hc (by
        have hscE : BitVec.ofNat 64 fr.frameScale = BitVec.ofInt 64 (fr.frameScale : Int) := rfl
        rw [hscE]; simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]
        exact congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hFail fun h => hc (by
        simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]
        exact congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hFail fun h => hc (by
        simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]
        exact congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hFail fun h => hc (by
        simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]
        exact congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hFail fun h => hc (by
        have hscE : BitVec.ofNat 64 fr.frameScale = BitVec.ofInt 64 (fr.frameScale : Int) := rfl
        rw [hscE]; simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add,
          vkFillet_bv64_ofInt_sub]
        exact congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  ftactic =>
  rename_i hscl hsch huxB huyB huzB hvxB hvyB hvzB hwxB hwyB hwzB huuE hvvE hwwE huvE hvwE hwuE
  have hscLo : 1 ≤ fr.frameScale := by
    have h1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
    rw [h1, Nat.mod_eq_of_lt hsc64] at hscl; omega
  have hscHi : fr.frameScale ≤ 128 := by
    have h1 : BitVec.toNat (128 : BitVec 64) = 128 := rfl
    rw [h1, Nat.mod_eq_of_lt hsc64] at hsch; omega
  have hux := vkFillet_bv64_shift_ok huxR (B := 128) (by decide) huxB
  have huy := vkFillet_bv64_shift_ok huyR (B := 128) (by decide) huyB
  have huz := vkFillet_bv64_shift_ok huzR (B := 128) (by decide) huzB
  have hvx := vkFillet_bv64_shift_ok hvxR (B := 128) (by decide) hvxB
  have hvy := vkFillet_bv64_shift_ok hvyR (B := 128) (by decide) hvyB
  have hvz := vkFillet_bv64_shift_ok hvzR (B := 128) (by decide) hvzB
  have hwx := vkFillet_bv64_shift_ok hwxR (B := 128) (by decide) hwxB
  have hwy := vkFillet_bv64_shift_ok hwyR (B := 128) (by decide) hwyB
  have hwz := vkFillet_bv64_shift_ok hwzR (B := 128) (by decide) hwzB
  have hBnd := vkFillet_frame_in_i64 ⟨hscLo, hscHi⟩ hux huy huz hvx hvy hvz hwx hwy hwz
  dsimp only at hBnd
  have hscE : BitVec.ofNat 64 fr.frameScale = BitVec.ofInt 64 (fr.frameScale : Int) := rfl
  have h0E : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  rw [hscE] at huuE hvvE hwwE hc
  rw [h0E] at huvE hvwE hwuE
  simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add] at huuE hvvE hwwE huvE hvwE hwuE
  simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add, vkFillet_bv64_ofInt_sub] at hc
  have huu := (vkFillet_bv64_ofInt_eq_iff (b := (fr.frameScale : Int) * (fr.frameScale : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp huuE
  have hvv := (vkFillet_bv64_ofInt_eq_iff (b := (fr.frameScale : Int) * (fr.frameScale : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp hvvE
  have hww := (vkFillet_bv64_ofInt_eq_iff (b := (fr.frameScale : Int) * (fr.frameScale : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp hwwE
  have huv :=
    (vkFillet_bv64_ofInt_eq_iff (b := 0) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp huvE
  have hvw :=
    (vkFillet_bv64_ofInt_eq_iff (b := 0) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hvwE
  have hwu :=
    (vkFillet_bv64_ofInt_eq_iff (b := 0) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hwuE
  have hdet := (vkFillet_bv64_ofInt_eq_iff
    (b := (fr.frameScale : Int) * (fr.frameScale : Int) * (fr.frameScale : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp hc
  exact hOk ⟨hscLo, hscHi, hux.1, hux.2, huy.1, huy.2, huz.1, huz.2,
    hvx.1, hvx.2, hvy.1, hvy.2, hvz.1, hvz.2, hwx.1, hwx.2, hwy.1, hwy.2, hwz.1, hwz.2,
    huu, hvv, hww, huv, hvw, hwu, hdet⟩

/-! ## 4. Function 23 (Export 13): `vkFillet_chamfer_dihedral_plane_wp` -/

public theorem vkFillet_chamfer_dihedral_plane_wp (Γ : Env)
    (hQN : Γ.Has "brep_vkfillet_check_qnorm" vkFilletCheckQNormSpec) :
    ∀ xs m Q X, vkFilletChamferDihedralPlaneSpec xs m Q X →
      Func.wp Γ brep_vkfillet_chamfer_dihedral_plane.body xs m Q X := by
  dsimp only [brep_vkfillet_chamfer_dihedral_plane]
  rintro ⟨inPtr, outPtr, ⟨⟩⟩ m Q X ⟨inp, R, hm0, hRro, hQ⟩
  have hInRo := chamferInRoAt_frame hm0 hRro
  rcases hInRo with ⟨hp0xR, hp0yR, hp0zR, hn1xR, hn1yR, hn1zR, hs1R, hn2xR, hn2yR, hn2zR, hs2R,
    hqR, hd1R, hd2R, hdenR, hcvxR,
    lp0x, lp0y, lp0z, ln1x, ln1y, ln1z, ls1, ln2x, ln2y, ln2z, ls2, lq, ld1, ld2, lden, lcvx⟩
  let P := VkFilletDihedralChamferInValid inp
  have hFail : ¬ P → Q (3#64, ()) m := fun hN =>
    hQ 3#64 m (Or.inr rfl) (fail3_iff hN) (fun h => absurd h (by decide)) (fun _ => rfl)
  have hOk : ∀ m', P →
      (VkFilletDihedralChamferOutAt outPtr (vkFilletComputeDihedralChamfer inp) ⋆ R) m' →
      Q (1#64, ()) m' := fun m' hP hm' =>
    hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩ (fun _ => hm') (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_chamfer_dihedral_plane_body]
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lp0x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lp0y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lp0z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln1x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln1y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln1z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ls1
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln2x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln2y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln2z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ls2
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lq
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ld1
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ld2
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lden
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcvx
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => vkFillet_bv64_shift_fail hp0xR (B := 16384) (by decide)
        (by assumption) h.1
  · ftactic =>
      exact hFail fun h => vkFillet_bv64_shift_fail hp0yR (B := 16384) (by decide)
        (by assumption) h.2.1
  · ftactic =>
      exact hFail fun h => vkFillet_bv64_shift_fail hp0zR (B := 16384) (by decide)
        (by assumption) h.2.2.1
  ftactic =>
  rename_i gp0x gp0y
  have hp0xB := vkFillet_bv64_shift_ok hp0xR (B := 16384) (by decide) gp0x
  have hp0yB := vkFillet_bv64_shift_ok hp0yR (B := 16384) (by decide) gp0y
  have hp0zB := vkFillet_bv64_shift_ok hp0zR (B := 16384) (by decide) hc
  apply wp_call_of_spec; apply hQN; dsimp only [vals, Arg.val, vkFilletCheckQNormSpec]
  intro rc1 _ hIff1
  rw [vkFillet_bv64_ofInt_toInt hn1xR, vkFillet_bv64_ofInt_toInt hn1yR,
      vkFillet_bv64_ofInt_toInt hn1zR, vkFillet_bv64_ofInt_toInt hs1R,
      vkFillet_bv64_ofInt_toInt hqR] at hIff1
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc1 ≠ 1#64) (hIff1.mpr h.2.2.2.1)
  ftactic =>
  have hqn1 : VkFilletQNormValid inp.n1x inp.n1y inp.n1z inp.s1 inp.normQ :=
    hIff1.mp (by assumption)
  apply wp_call_of_spec; apply hQN; dsimp only [vals, Arg.val, vkFilletCheckQNormSpec]
  intro rc2 _ hIff2
  rw [vkFillet_bv64_ofInt_toInt hn2xR, vkFillet_bv64_ofInt_toInt hn2yR,
      vkFillet_bv64_ofInt_toInt hn2zR, vkFillet_bv64_ofInt_toInt hs2R,
      vkFillet_bv64_ofInt_toInt hqR] at hIff2
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc2 ≠ 1#64) (hIff2.mpr h.2.2.2.2.1)
  · ftactic => exact hFail fun h => slt_lo_contra 1#64 hd1R (by assumption) h.2.2.2.2.2.1.1
  · ftactic => exact hFail fun h => slt_hi_contra 1024#64 hd1R (by assumption) h.2.2.2.2.2.1.2
  · ftactic => exact hFail fun h => slt_lo_contra 1#64 hd2R (by assumption) h.2.2.2.2.2.2.1.1
  · ftactic => exact hFail fun h => slt_hi_contra 1024#64 hd2R (by assumption) h.2.2.2.2.2.2.1.2
  · ftactic => exact hFail fun h => slt_lo_contra 1#64 hdenR (by assumption) h.2.2.2.2.2.2.2.1.1
  · ftactic => exact hFail fun h => slt_hi_contra 1024#64 hdenR (by assumption) h.2.2.2.2.2.2.2.1.2
  · ftactic => exact hFail fun h => sign_shift_fail hcvxR (by assumption) h.2.2.2.2.2.2.2.2.1
  · ftactic => exact hFail fun h => sign_zero_fail hcvxR (by assumption) h.2.2.2.2.2.2.2.2.1
  · ftactic =>
      have hqn2 : VkFilletQNormValid inp.n2x inp.n2y inp.n2z inp.s2 inp.normQ :=
        hIff2.mp (by assumption)
      have hCsqR := crossSq_in_i64_of_qnorms hqn1 hqn2
      exact hFail fun h => by
        have hle := vkFillet_bv64_sle_true.mp (by assumption)
        simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add] at hle
        rw [vkFillet_bv64_ofInt_toInt hCsqR] at hle
        have h0 : (0 : BitVec 64).toInt = 0 := rfl
        have hpos := h.2.2.2.2.2.2.2.2.2; omega
  ftactic =>
  rename_i _ hrc2 hd1l hd1h hd2l hd2h hdenl hdenh hcvxS hcvxN
  have hqn2 : VkFilletQNormValid inp.n2x inp.n2y inp.n2z inp.s2 inp.normQ := hIff2.mp hrc2
  have hd1Ok : vkFilletV2ValidDist inp.d1Num :=
    ⟨slt_lo_ok 1#64 hd1R hd1l, slt_hi_ok 1024#64 hd1R hd1h⟩
  have hd2Ok : vkFilletV2ValidDist inp.d2Num :=
    ⟨slt_lo_ok 1#64 hd2R hd2l, slt_hi_ok 1024#64 hd2R hd2h⟩
  have hdenOk : vkFilletV2ValidDist inp.den :=
    ⟨slt_lo_ok 1#64 hdenR hdenl, slt_hi_ok 1024#64 hdenR hdenh⟩
  have hcvxOk : vkFilletValidSign inp.convex := sign_of_shift_ne0 hcvxR hcvxS hcvxN
  have hCsqR := crossSq_in_i64_of_qnorms hqn1 hqn2
  have hCsqPos : 0 <
      (inp.n1y * inp.n2z - inp.n1z * inp.n2y) * (inp.n1y * inp.n2z - inp.n1z * inp.n2y) +
      (inp.n1z * inp.n2x - inp.n1x * inp.n2z) * (inp.n1z * inp.n2x - inp.n1x * inp.n2z) +
      (inp.n1x * inp.n2y - inp.n1y * inp.n2x) * (inp.n1x * inp.n2y - inp.n1y * inp.n2x) := by
    have hgt := vkFillet_bv64_sle_false.mp hc
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add] at hgt
    rw [vkFillet_bv64_ofInt_toInt hCsqR] at hgt
    have h0 : (0 : BitVec 64).toInt = 0 := rfl; omega
  have hP : P := ⟨hp0xB, hp0yB, hp0zB, hqn1, hqn2, hd1Ok, hd2Ok, hdenOk, hcvxOk, hCsqPos⟩
  let outM := vkFilletComputeDihedralChamfer inp
  have hOutB := vkFillet_chamferDihedral_in_i64 hP
  obtain ⟨mA, mB, hu, hdj, ⟨ws, hwsLen, hArr⟩, hR⟩ := sep_iff.mp hm0
  have hmArr : (array64 outPtr ws ⋆ R) m := sep_iff.mpr ⟨mA, mB, hu, hdj, hArr, hR⟩
  let vs : List (BitVec 64) :=
    [ BitVec.ofNat 64 outM.surfKind, BitVec.ofInt 64 outM.orient, BitVec.ofInt 64 outM.ax
    , BitVec.ofInt 64 outM.ay, BitVec.ofInt 64 outM.az, BitVec.ofInt 64 outM.crossSq
    , BitVec.ofInt 64 outM.nbx, BitVec.ofInt 64 outM.nby, BitVec.ofInt 64 outM.nbz
    , BitVec.ofInt 64 outM.dBevelNum, BitVec.ofInt 64 outM.dBevelDen
    , BitVec.ofInt 64 outM.clearanceNum, BitVec.ofInt 64 outM.q1x, BitVec.ofInt 64 outM.q1y
    , BitVec.ofInt 64 outM.q1z, BitVec.ofInt 64 outM.q2x, BitVec.ofInt 64 outM.q2y
    , BitVec.ofInt 64 outM.q2z, BitVec.ofInt 64 outM.qDen, BitVec.ofInt 64 outM.cpx
    , BitVec.ofInt 64 outM.cpy, BitVec.ofInt 64 outM.cpz, BitVec.ofInt 64 outM.cpDen
    , BitVec.ofNat 64 outM.certOk ]
  obtain ⟨hStOk, hmFin⟩ := vkFillet_array64_storeSeq0 (vs := vs) (by simp [vs, hwsLen]) hmArr
  clear hmArr hArr hm0 lp0x lp0y lp0z ln1x ln1y ln1z ls1 ln2x ln2y ln2z ls2 lq ld1 ld2 lden lcvx
  simp only [vs, vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at hStOk hmFin
  rcases hStOk with ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11,
    o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, _⟩
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o0
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o1
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.ax) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub]) o2
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.ay) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub]) o3
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.az) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub]) o4
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.crossSq) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o5
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.nbx) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_add]) o6
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.nby) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_add]) o7
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.nbz) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_add]) o8
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.dBevelNum) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o9
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o10
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.clearanceNum) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul]) o11
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.q1x) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o12
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.q1y) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o13
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.q1z) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o14
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.q2x) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o15
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.q2y) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o16
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.q2z) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o17
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.qDen) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o18
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.cpx) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o19
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.cpy) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o20
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.cpz) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o21
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.cpDen) (by
      simp only [outM, vkFilletComputeDihedralChamfer, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o22
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o23
  fsteps_nogrp; ftactic =>
  apply hOk _ hP
  obtain ⟨mA', mB', hu', hdj', hA', hB'⟩ := sep_iff.mp hmFin
  refine sep_iff.mpr ⟨mA', mB', hu', hdj', ?_, hB'⟩
  refine ⟨show 1 < 2 ^ 64 from by decide, hcvxR,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, show 1 < 2 ^ 64 from by decide, hA'⟩

/-! ## 5. Function 24 (Export 14): `vkFillet_chamfer_cyl_countersink_wp` -/

public theorem vkFillet_chamfer_cyl_countersink_wp (Γ : Env)
    (hFr : Γ.Has "brep_vkfillet_check_frame" vkFilletCheckFrameSpec) :
    ∀ xs m Q X, vkFilletChamferCylCountersinkSpec xs m Q X →
      Func.wp Γ brep_vkfillet_chamfer_cyl_countersink.body xs m Q X := by
  dsimp only [brep_vkfillet_chamfer_cyl_countersink]
  rintro ⟨frPtr, inPtr, outPtr, ⟨⟩⟩ m Q X ⟨fr, inp, R, hm0, hRro, hQ⟩
  have hFrRo := frameRoAt_frame hm0 (fun mR h => (hRro mR h).1)
  have hInRo := csinkInRoAt_frame hm0 (fun mR h => (hRro mR h).2)
  let P := VkFilletCountersinkValid fr inp
  have hFail : ¬ P → Q (3#64, ()) m := fun hN =>
    hQ 3#64 m (Or.inr rfl) (fail3_iff hN) (fun h => absurd h (by decide)) (fun _ => rfl)
  have hOk : ∀ m', P →
      (VkFilletCountersinkOutAt outPtr (vkFilletComputeCountersink fr inp) ⋆ R) m' →
      Q (1#64, ()) m' := fun m' hP hm' =>
    hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩ (fun _ => hm') (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_chamfer_cyl_countersink_body]
  sym =>
  fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hFr; dsimp only [vals, Arg.val, vkFilletCheckFrameSpec]
  refine ⟨fr, hFrRo, fun rcFr _ hIffFr => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rcFr ≠ 1#64) (hIffFr.mpr h.1)
  ftactic =>
  have hfrV : fr.Valid := hIffFr.mp (by assumption)
  rcases hInRo with ⟨hccxR, hccyR, hcczR, hrcR, hcoR, hcpxR, hcpyR, hcpzR,
    hwpxR, hwpyR, hwpzR, hdaxR, hdradR, hsid64,
    lccx, lccy, lccz, lrc, lco, lcpx, lcpy, lcpz, lwpx, lwpy, lwpz, ldax, ldrad, lsid⟩
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lccx
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lccy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lccz
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lrc
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lco
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcpx
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcpy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcpz
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lwpx
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lwpy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lwpz
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ldax
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ldrad
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lsid
  fsteps_nogrp
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hccxR (B := 16384) (by decide)
          (by assumption) h.2.1
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hccyR (B := 16384) (by decide)
          (by assumption) h.2.2.1
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hcczR (B := 16384) (by decide)
          (by assumption) h.2.2.2.1
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hcpxR (B := 16384) (by decide)
          (by assumption) h.2.2.2.2.1
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hcpyR (B := 16384) (by decide)
          (by assumption) h.2.2.2.2.2.1
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hcpzR (B := 16384) (by decide)
          (by assumption) h.2.2.2.2.2.2.1
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hwpxR (B := 128) (by decide)
          (by assumption) ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hwpyR (B := 128) (by decide)
          (by assumption) ⟨h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hwpzR (B := 128) (by decide)
          (by assumption) ⟨h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · ftactic =>
        exact hFail fun h => slt_lo_contra 1#64 hrcR (by assumption) h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · ftactic =>
        exact hFail fun h => slt_hi_contra 16384#64 hrcR
          (by assumption) h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
  · ftactic =>
        exact hFail fun h => sign_shift_fail hcoR (by assumption) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · ftactic =>
        exact hFail fun h => sign_zero_fail hcoR (by assumption) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · ftactic =>
        exact hFail fun h => slt_lo_contra 1#64 hdaxR
          (by assumption) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · ftactic =>
        exact hFail fun h => slt_hi_contra 16384#64 hdaxR
          (by assumption) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
  · ftactic =>
        exact hFail fun h => slt_lo_contra 1#64 hdradR
          (by assumption) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · ftactic =>
        exact hFail fun h => slt_hi_contra 16384#64 hdradR
          (by assumption) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
  · ftactic =>
      exact hFail fun h => by
        have hlt := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hge : 4294967296 ≤ inp.surfId % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hsid64] at hge; omega
  · ftactic =>
      exact hFail fun h => by
        have hrcV := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hcoV := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hdrV := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hrplR : vkFilletInI64Range (inp.rCyl - inp.cylOut * inp.dRad) := by
          rcases hcoV with h1 | h1 <;> rw [h1] <;> unfold vkFilletInI64Range <;>
            unfold vkFilletV2ValidRadius vkFilletV2CoordBound at hrcV hdrV <;> omega
        have h1 : (BitVec.ofInt 64 (inp.rCyl - inp.cylOut * inp.dRad)).slt 1#64 = true := by
          simp only [← vkFillet_bv64_ofInt_sub, ← vkFillet_bv64_ofInt_mul]; assumption
        exact slt_lo_contra 1#64 hrplR h1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · ftactic =>
      exact hFail fun h => by
        have hrcV := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hcoV := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hdrV := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hrplR : vkFilletInI64Range (inp.rCyl - inp.cylOut * inp.dRad) := by
          rcases hcoV with h1 | h1 <;> rw [h1] <;> unfold vkFilletInI64Range <;>
            unfold vkFilletV2ValidRadius vkFilletV2CoordBound at hrcV hdrV <;> omega
        have h1 : (16384#64 : BitVec 64).slt
            (BitVec.ofInt 64 (inp.rCyl - inp.cylOut * inp.dRad)) = true := by
          simp only [← vkFillet_bv64_ofInt_sub, ← vkFillet_bv64_ofInt_mul]; assumption
        exact slt_hi_contra 16384#64 hrplR h1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
  ftactic =>
  rename_i gccx gccy gccz gcpx gcpy gcpz gwpx gwpy gwpz grcl grch gcoS gcoN gdaxl gdaxh gdrl gdrh
    gsid grplLo
  have hccxB := vkFillet_bv64_shift_ok hccxR (B := 16384) (by decide) gccx
  have hccyB := vkFillet_bv64_shift_ok hccyR (B := 16384) (by decide) gccy
  have hcczB := vkFillet_bv64_shift_ok hcczR (B := 16384) (by decide) gccz
  have hcpxB := vkFillet_bv64_shift_ok hcpxR (B := 16384) (by decide) gcpx
  have hcpyB := vkFillet_bv64_shift_ok hcpyR (B := 16384) (by decide) gcpy
  have hcpzB := vkFillet_bv64_shift_ok hcpzR (B := 16384) (by decide) gcpz
  have hwpxB := vkFillet_bv64_shift_ok hwpxR (B := 128) (by decide) gwpx
  have hwpyB := vkFillet_bv64_shift_ok hwpyR (B := 128) (by decide) gwpy
  have hwpzB := vkFillet_bv64_shift_ok hwpzR (B := 128) (by decide) gwpz
  have hrcOk : vkFilletV2ValidRadius inp.rCyl :=
    ⟨slt_lo_ok 1#64 hrcR grcl, slt_hi_ok 16384#64 hrcR grch⟩
  have hcoOk : vkFilletValidSign inp.cylOut := sign_of_shift_ne0 hcoR gcoS gcoN
  have hdaxOk : vkFilletV2ValidRadius inp.dAx :=
    ⟨slt_lo_ok 1#64 hdaxR gdaxl, slt_hi_ok 16384#64 hdaxR gdaxh⟩
  have hdradOk : vkFilletV2ValidRadius inp.dRad :=
    ⟨slt_lo_ok 1#64 hdradR gdrl, slt_hi_ok 16384#64 hdradR gdrh⟩
  have hsidLt : inp.surfId < 2 ^ 32 := by
    have h1 : BitVec.toNat (4294967296 : BitVec 64) = 4294967296 := rfl
    rw [h1, Nat.mod_eq_of_lt hsid64] at gsid; omega
  have hrplR : vkFilletInI64Range (inp.rCyl - inp.cylOut * inp.dRad) := by
    rcases hcoOk with h1 | h1 <;> rw [h1] <;> unfold vkFilletInI64Range <;>
      unfold vkFilletV2ValidRadius vkFilletV2CoordBound at hrcOk hdradOk <;> omega
  have hrplBv : BitVec.ofInt 64 inp.rCyl - BitVec.ofInt 64 inp.cylOut * BitVec.ofInt 64 inp.dRad =
      BitVec.ofInt 64 (inp.rCyl - inp.cylOut * inp.dRad) := by
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]
  have hrplOk : vkFilletV2ValidRadius (inp.rCyl - inp.cylOut * inp.dRad) :=
    ⟨slt_lo_ok 1#64 hrplR (by rw [← hrplBv]; exact grplLo),
     slt_hi_ok 16384#64 hrplR (by rw [← hrplBv]; exact hc)⟩
  rcases hFrRo with ⟨hsc64, huxR, huyR, huzR, hvxR, hvyR, hvzR, hwxR, hwyR, hwzR,
    lsc, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz⟩
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lsc
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lux
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 luy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 luz
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lvx
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lvy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lvz
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lwx
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lwy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lwz
  ftactic =>
  let psI := vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz
  have hpsSign : psI = 1 ∨ psI = -1 := by unfold psI vkFilletPlaneSgnOfDot; split <;> simp
  have hpsR : vkFilletInI64Range psI := by
    unfold vkFilletInI64Range; rcases hpsSign with h1 | h1 <;> omega
  have hDotWR := dotW_in_i64 hwpxB hwpyB hwpzB
    ⟨hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hDotBv :
      BitVec.ofInt 64 inp.wpx * BitVec.ofInt 64 fr.wx +
      BitVec.ofInt 64 inp.wpy * BitVec.ofInt 64 fr.wy +
      BitVec.ofInt 64 inp.wpz * BitVec.ofInt 64 fr.wz =
      BitVec.ofInt 64 (inp.wpx * fr.wx + inp.wpy * fr.wy + inp.wpz * fr.wz) := by
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]
  sym =>
  fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := [i64]) (P := fun (psBv, ()) m1 => m = m1 ∧ psBv = BitVec.ofInt 64 psI)
  · rintro _J ⟨psBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
    have hpsWxR : vkFilletInI64Range (psI * fr.wx) := by
      have := hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold vkFilletNormBound at *; rcases hpsSign with h1 | h1 <;> rw [h1] <;>
        unfold vkFilletInI64Range <;> omega
    have hpsWyR : vkFilletInI64Range (psI * fr.wy) := by
      have :=
        hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold vkFilletNormBound at *; rcases hpsSign with h1 | h1 <;> rw [h1] <;>
        unfold vkFilletInI64Range <;> omega
    have hpsWzR : vkFilletInI64Range (psI * fr.wz) := by
      have := hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have := hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold vkFilletNormBound at *; rcases hpsSign with h1 | h1 <;> rw [h1] <;>
        unfold vkFilletInI64Range <;> omega
    sym =>
    fsteps_nogrp
    · ftactic =>
        exact hFail fun h => hc (by
          rw [vkFillet_bv64_ofInt_mul]
          exact congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic =>
        exact hFail fun h => hc (by
          rw [vkFillet_bv64_ofInt_mul]
          exact congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic =>
        exact hFail fun h => hc (by
          rw [vkFillet_bv64_ofInt_mul]
          exact congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    ftactic =>
    rename_i hwxEq hwyEq
    have hwpxE : inp.wpx = psI * fr.wx :=
      (vkFillet_bv64_ofInt_eq_iff hwpxR hpsWxR).mp (by rwa [vkFillet_bv64_ofInt_mul] at hwxEq)
    have hwpyE : inp.wpy = psI * fr.wy :=
      (vkFillet_bv64_ofInt_eq_iff hwpyR hpsWyR).mp (by rwa [vkFillet_bv64_ofInt_mul] at hwyEq)
    have hwpzE : inp.wpz = psI * fr.wz :=
      (vkFillet_bv64_ofInt_eq_iff hwpzR hpsWzR).mp (by rwa [vkFillet_bv64_ofInt_mul] at hc)
    have hP : P := ⟨hfrV, hccxB, hccyB, hcczB, hcpxB, hcpyB, hcpzB,
      hwpxB.1, hwpxB.2, hwpyB.1, hwpyB.2, hwpzB.1, hwpzB.2,
      hrcOk, hcoOk, hdaxOk, hdradOk, hsidLt, hrplOk, hwpxE, hwpyE, hwpzE⟩
    let outM := vkFilletComputeCountersink fr inp
    have hOutB := vkFillet_countersink_in_i64 hP
    obtain ⟨mA, mB, hu, hdj, ⟨ws, hwsLen, hArr⟩, hR⟩ := sep_iff.mp hm0
    have hmArr : (array64 outPtr ws ⋆ R) m := sep_iff.mpr ⟨mA, mB, hu, hdj, hArr, hR⟩
    let vs : List (BitVec 64) :=
      [ BitVec.ofNat 64 outM.surfKind, BitVec.ofNat 64 outM.surfId, BitVec.ofNat 64 outM.frameScale
      , BitVec.ofInt 64 outM.ux, BitVec.ofInt 64 outM.uy, BitVec.ofInt 64 outM.uz
      , BitVec.ofInt 64 outM.vx, BitVec.ofInt 64 outM.vy, BitVec.ofInt 64 outM.vz
      , BitVec.ofInt 64 outM.wx, BitVec.ofInt 64 outM.wy, BitVec.ofInt 64 outM.wz
      , BitVec.ofInt 64 outM.r1, BitVec.ofInt 64 outM.r2
      , BitVec.ofInt 64 outM.apexXNum, BitVec.ofInt 64 outM.apexYNum
      , BitVec.ofInt 64 outM.apexZNum, BitVec.ofInt 64 outM.apexDen
      , BitVec.ofInt 64 outM.o0XNum, BitVec.ofInt 64 outM.o0YNum
      , BitVec.ofInt 64 outM.o0ZNum, BitVec.ofInt 64 outM.o0Den
      , BitVec.ofInt 64 outM.rPlane, BitVec.ofInt 64 outM.rCyl
      , BitVec.ofInt 64 outM.zLoNum, BitVec.ofInt 64 outM.zHiNum
      , BitVec.ofInt 64 outM.zDen, BitVec.ofInt 64 outM.planeSgn
      , BitVec.ofInt 64 outM.cylOut, BitVec.ofNat 64 outM.certOk ]
    obtain ⟨hStOk, hmFin⟩ := vkFillet_array64_storeSeq0 (vs := vs) (by simp [vs, hwsLen]) hmArr
    clear hmArr hArr hm0 lccx lccy lccz lrc lco lcpx lcpy lcpz lwpx lwpy lwpz ldax ldrad lsid
      lsc lux luy luz lvx lvy lvz lwx lwy lwz
    simp only [vs, vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at hStOk hmFin
    rcases hStOk with ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15,
      o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, _⟩
    have hscE : BitVec.ofNat 64 fr.frameScale = BitVec.ofInt 64 (fr.frameScale : Int) := rfl
    sym =>
    fsteps_nogrp; ftactic =>
    apply wp_join_group (ts := [i64, i64])
      (P := fun (zloBv, zhiBv, ()) m2 => m = m2 ∧
        zloBv = BitVec.ofInt 64 outM.zLoNum ∧ zhiBv = BitVec.ofInt 64 outM.zHiNum)
    · rintro _J2 ⟨zloBv, zhiBv, ⟨⟩⟩ m2 ⟨rfl, rfl, rfl⟩
      sym =>
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o0
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o1
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o2
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o3
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o4
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o5
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o6
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o7
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o8
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o9
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o10
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o11
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o12
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o13
      fsteps_nogrp; ftactic =>
        apply wp_store64_val (BitVec.ofInt 64 outM.apexXNum) (by
          rw [hscE]; simp only [outM, vkFilletComputeCountersink, psI,
            vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o14
      fsteps_nogrp; ftactic =>
        apply wp_store64_val (BitVec.ofInt 64 outM.apexYNum) (by
          rw [hscE]; simp only [outM, vkFilletComputeCountersink, psI,
            vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o15
      fsteps_nogrp; ftactic =>
        apply wp_store64_val (BitVec.ofInt 64 outM.apexZNum) (by
          rw [hscE]; simp only [outM, vkFilletComputeCountersink, psI,
            vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o16
      fsteps_nogrp; ftactic =>
        apply wp_store64_val (BitVec.ofInt 64 outM.apexDen) (by
          rw [hscE]; simp only [outM, vkFilletComputeCountersink, vkFillet_bv64_ofInt_mul]) o17
      fsteps_nogrp; ftactic =>
        apply wp_store64_val (BitVec.ofInt 64 outM.o0XNum) (by
          rw [hscE]; simp only [outM, vkFilletComputeCountersink,
            vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o18
      fsteps_nogrp; ftactic =>
        apply wp_store64_val (BitVec.ofInt 64 outM.o0YNum) (by
          rw [hscE]; simp only [outM, vkFilletComputeCountersink,
            vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o19
      fsteps_nogrp; ftactic =>
        apply wp_store64_val (BitVec.ofInt 64 outM.o0ZNum) (by
          rw [hscE]; simp only [outM, vkFilletComputeCountersink,
            vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o20
      fsteps_nogrp; ftactic =>
        apply wp_store64_val (BitVec.ofInt 64 outM.o0Den) (by
          rw [hscE]; simp only [outM, vkFilletComputeCountersink, vkFillet_bv64_ofInt_mul]) o21
      fsteps_nogrp; ftactic => apply wp_store64_val (BitVec.ofInt 64 outM.rPlane) hrplBv o22
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o23
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o24
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o25
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o26
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o27
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o28
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o29
      fsteps_nogrp; ftactic =>
      apply hOk _ hP
      obtain ⟨mA', mB', hu', hdj', hA', hB'⟩ := sep_iff.mp hmFin
      refine sep_iff.mpr ⟨mA', mB', hu', hdj', ?_, hB'⟩
      exact ⟨show 3 < 2 ^ 64 from by decide, hsid64, hsc64, huxR, huyR, huzR, hvxR, hvyR, hvzR,
        hwxR, hwyR, hwzR, hdradR, hdaxR,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, hrcR, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, hpsR, hcoR, show 1 < 2 ^ 64 from by decide, hA'⟩
    · intro J2 hJ2
      have hzPlR : vkFilletInI64Range ((inp.rCyl - inp.cylOut * inp.dRad) * inp.dAx) := by
        unfold vkFilletV2ValidRadius vkFilletV2CoordBound at hrplOk hdaxOk
        have h1 := Int.mul_le_mul hrplOk.1 hdaxOk.1 (by omega) (by omega)
        have h2 := Int.mul_le_mul hrplOk.2 hdaxOk.2 (by omega) (by omega)
        unfold vkFilletInI64Range; omega
      have hzCyR : vkFilletInI64Range (inp.rCyl * inp.dAx) := by
        unfold vkFilletV2ValidRadius vkFilletV2CoordBound at hrcOk hdaxOk
        have h1 := Int.mul_le_mul hrcOk.1 hdaxOk.1 (by omega) (by omega)
        have h2 := Int.mul_le_mul hrcOk.2 hdaxOk.2 (by omega) (by omega)
        unfold vkFilletInI64Range; omega
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hlt : inp.rCyl * inp.dAx < (inp.rCyl - inp.cylOut * inp.dRad) * inp.dAx := by
            have := vkFillet_bv64_slt_true.mp hc
            rw [hrplBv, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_mul,
              vkFillet_bv64_ofInt_toInt hzCyR, vkFillet_bv64_ofInt_toInt hzPlR] at this; exact this
          refine ⟨rfl, ?_, ?_⟩ <;>
            simp only [outM, vkFilletComputeCountersink, hlt, ↓reduceIte,
              vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]
      · ftactic =>
          have hge : ¬ inp.rCyl * inp.dAx < (inp.rCyl - inp.cylOut * inp.dRad) * inp.dAx := by
            have := vkFillet_bv64_slt_false.mp hc
            rw [hrplBv, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_mul,
              vkFillet_bv64_ofInt_toInt hzCyR, vkFillet_bv64_ofInt_toInt hzPlR] at this; omega
          refine ⟨rfl, ?_, ?_⟩ <;>
            simp only [outM, vkFilletComputeCountersink, hge, ↓reduceIte,
              vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]
  · intro J hJ
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : inp.wpx * fr.wx + inp.wpy * fr.wy + inp.wpz * fr.wz < 0 := by
          have := vkFillet_bv64_slt_true.mp hc
          have h0 : (0 : BitVec 64).toInt = 0 := rfl
          rw [hDotBv, vkFillet_bv64_ofInt_toInt hDotWR, h0] at this; exact this
        refine ⟨rfl, ?_⟩; unfold psI vkFilletPlaneSgnOfDot; simp only [hlt, ↓reduceIte]; rfl
    · ftactic =>
        have hge : ¬ inp.wpx * fr.wx + inp.wpy * fr.wy + inp.wpz * fr.wz < 0 := by
          have := vkFillet_bv64_slt_false.mp hc
          have h0 : (0 : BitVec 64).toInt = 0 := rfl
          rw [hDotBv, vkFillet_bv64_ofInt_toInt hDotWR, h0] at this; omega
        refine ⟨rfl, ?_⟩; unfold psI vkFilletPlaneSgnOfDot; simp only [hge, ↓reduceIte]; rfl

/-! ## 6. Function 25 (Export 15): `vkFillet_blend_dihedral_cyl_wp` -/

public theorem vkFillet_blend_dihedral_cyl_wp (Γ : Env)
    (hQN : Γ.Has "brep_vkfillet_check_qnorm" vkFilletCheckQNormSpec) :
    ∀ xs m Q X, vkFilletBlendDihedralCylSpec xs m Q X →
      Func.wp Γ brep_vkfillet_blend_dihedral_cyl.body xs m Q X := by
  dsimp only [brep_vkfillet_blend_dihedral_cyl]
  rintro ⟨inPtr, outPtr, ⟨⟩⟩ m Q X ⟨inp, R, hm0, hRro, hQ⟩
  have hInRo := dcylInRoAt_frame hm0 hRro
  rcases hInRo with ⟨hp0xR, hp0yR, hp0zR, hn1xR, hn1yR, hn1zR, hs1R, hn2xR, hn2yR, hn2zR, hs2R,
    hqR, hrR, hcvxR,
    lp0x, lp0y, lp0z, ln1x, ln1y, ln1z, ls1, ln2x, ln2y, ln2z, ls2, lq, lr, lcvx⟩
  let P := VkFilletDihedralCylInValid inp
  have hFail : ¬ P → Q (3#64, ()) m := fun hN =>
    hQ 3#64 m (Or.inr rfl) (fail3_iff hN) (fun h => absurd h (by decide)) (fun _ => rfl)
  have hOk : ∀ m', P →
      (VkFilletDihedralCylOutAt outPtr (vkFilletComputeDihedralCyl inp) ⋆ R) m' →
      Q (1#64, ()) m' := fun m' hP hm' =>
    hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩ (fun _ => hm') (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_blend_dihedral_cyl_body]
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lp0x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lp0y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lp0z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln1x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln1y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln1z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ls1
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln2x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln2y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln2z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ls2
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lq
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lr
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcvx
  fsteps_nogrp
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hp0xR (B := 16384) (by decide)
          (by assumption) h.1
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hp0yR (B := 16384) (by decide)
          (by assumption) h.2.1
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hp0zR (B := 16384) (by decide)
          (by assumption) h.2.2.1
  ftactic =>
  rename_i gp0x gp0y
  have hp0xB := vkFillet_bv64_shift_ok hp0xR (B := 16384) (by decide) gp0x
  have hp0yB := vkFillet_bv64_shift_ok hp0yR (B := 16384) (by decide) gp0y
  have hp0zB := vkFillet_bv64_shift_ok hp0zR (B := 16384) (by decide) hc
  apply wp_call_of_spec; apply hQN; dsimp only [vals, Arg.val, vkFilletCheckQNormSpec]
  intro rc1 _ hIff1
  rw [vkFillet_bv64_ofInt_toInt hn1xR, vkFillet_bv64_ofInt_toInt hn1yR,
      vkFillet_bv64_ofInt_toInt hn1zR, vkFillet_bv64_ofInt_toInt hs1R,
      vkFillet_bv64_ofInt_toInt hqR] at hIff1
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc1 ≠ 1#64) (hIff1.mpr h.2.2.2.1)
  ftactic =>
  have hqn1 : VkFilletQNormValid inp.n1x inp.n1y inp.n1z inp.s1 inp.normQ :=
    hIff1.mp (by assumption)
  apply wp_call_of_spec; apply hQN; dsimp only [vals, Arg.val, vkFilletCheckQNormSpec]
  intro rc2 _ hIff2
  rw [vkFillet_bv64_ofInt_toInt hn2xR, vkFillet_bv64_ofInt_toInt hn2yR,
      vkFillet_bv64_ofInt_toInt hn2zR, vkFillet_bv64_ofInt_toInt hs2R,
      vkFillet_bv64_ofInt_toInt hqR] at hIff2
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc2 ≠ 1#64) (hIff2.mpr h.2.2.2.2.1)
  · ftactic => exact hFail fun h => slt_lo_contra 1#64 hrR (by assumption) h.2.2.2.2.2.1.1
  · ftactic => exact hFail fun h => slt_hi_contra 16384#64 hrR (by assumption) h.2.2.2.2.2.1.2
  · ftactic => exact hFail fun h => sign_shift_fail hcvxR (by assumption) h.2.2.2.2.2.2.1
  · ftactic => exact hFail fun h => sign_zero_fail hcvxR (by assumption) h.2.2.2.2.2.2.1
  · ftactic =>
      have hqn2 : VkFilletQNormValid inp.n2x inp.n2y inp.n2z inp.s2 inp.normQ :=
        hIff2.mp (by assumption)
      have hDenR := crossSq_in_i64_of_qnorms hqn1 hqn2
      exact hFail fun h => by
        have hle := vkFillet_bv64_sle_true.mp (by assumption)
        simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add] at hle
        rw [vkFillet_bv64_ofInt_toInt hDenR] at hle
        have h0 : (0 : BitVec 64).toInt = 0 := rfl
        have hpos := h.2.2.2.2.2.2.2; omega
  ftactic =>
  rename_i _ hrc2 hrl hrh hcvxS hcvxN
  have hqn2 : VkFilletQNormValid inp.n2x inp.n2y inp.n2z inp.s2 inp.normQ := hIff2.mp hrc2
  have hrOk : vkFilletV2ValidRadius inp.radius :=
    ⟨slt_lo_ok 1#64 hrR hrl, slt_hi_ok 16384#64 hrR hrh⟩
  have hcvxOk : vkFilletValidSign inp.convex := sign_of_shift_ne0 hcvxR hcvxS hcvxN
  have hDenR := crossSq_in_i64_of_qnorms hqn1 hqn2
  have hDenPos : 0 <
      (inp.n1y * inp.n2z - inp.n1z * inp.n2y) * (inp.n1y * inp.n2z - inp.n1z * inp.n2y) +
      (inp.n1z * inp.n2x - inp.n1x * inp.n2z) * (inp.n1z * inp.n2x - inp.n1x * inp.n2z) +
      (inp.n1x * inp.n2y - inp.n1y * inp.n2x) * (inp.n1x * inp.n2y - inp.n1y * inp.n2x) := by
    have hgt := vkFillet_bv64_sle_false.mp hc
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add] at hgt
    rw [vkFillet_bv64_ofInt_toInt hDenR] at hgt
    have h0 : (0 : BitVec 64).toInt = 0 := rfl; omega
  have hP : P := ⟨hp0xB, hp0yB, hp0zB, hqn1, hqn2, hrOk, hcvxOk, hDenPos⟩
  let outM := vkFilletComputeDihedralCyl inp
  have hOutB := vkFillet_dihedralCyl_in_i64 hP
  obtain ⟨mA, mB, hu, hdj, ⟨ws, hwsLen, hArr⟩, hR⟩ := sep_iff.mp hm0
  have hmArr : (array64 outPtr ws ⋆ R) m := sep_iff.mpr ⟨mA, mB, hu, hdj, hArr, hR⟩
  let vs : List (BitVec 64) :=
    [ BitVec.ofNat 64 outM.surfKind, BitVec.ofInt 64 outM.orient, BitVec.ofInt 64 outM.radius
    , BitVec.ofInt 64 outM.normQ, BitVec.ofInt 64 outM.rSq, BitVec.ofInt 64 outM.denom
    , BitVec.ofInt 64 outM.c0x, BitVec.ofInt 64 outM.c0y, BitVec.ofInt 64 outM.c0z
    , BitVec.ofInt 64 outM.ax, BitVec.ofInt 64 outM.ay, BitVec.ofInt 64 outM.az
    , BitVec.ofInt 64 outM.l1x, BitVec.ofInt 64 outM.l1y, BitVec.ofInt 64 outM.l1z
    , BitVec.ofInt 64 outM.l1Denom, BitVec.ofInt 64 outM.l2x, BitVec.ofInt 64 outM.l2y
    , BitVec.ofInt 64 outM.l2z, BitVec.ofInt 64 outM.l2Denom
    , BitVec.ofInt 64 outM.g1Dot1, BitVec.ofInt 64 outM.g1Dot2
    , BitVec.ofNat 64 outM.certOk, BitVec.ofNat 64 outM.pad0 ]
  obtain ⟨hStOk, hmFin⟩ := vkFillet_array64_storeSeq0 (vs := vs) (by simp [vs, hwsLen]) hmArr
  clear hmArr hArr hm0 lp0x lp0y lp0z ln1x ln1y ln1z ls1 ln2x ln2y ln2z ls2 lq lr lcvx
  simp only [vs, vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at hStOk hmFin
  rcases hStOk with ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11,
    o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, _⟩
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o0
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o1
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o2
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o3
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.rSq) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_ofInt_mul]) o4
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.denom) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o5
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.c0x) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_zero_sub,
        vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o6
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.c0y) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_zero_sub,
        vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o7
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.c0z) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_zero_sub,
        vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o8
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.ax) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub]) o9
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.ay) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub]) o10
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.az) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub]) o11
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.l1x) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_zero_sub,
        vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o12
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.l1y) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_zero_sub,
        vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o13
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.l1z) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_zero_sub,
        vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o14
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.l1Denom) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o15
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.l2x) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_zero_sub,
        vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o16
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.l2y) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_zero_sub,
        vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o17
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.l2z) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_zero_sub,
        vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o18
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.l2Denom) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o19
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.g1Dot1) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_zero_sub,
        vkFillet_bv64_ofInt_mul]) o20
  fsteps_nogrp; ftactic =>
    apply wp_store64_val (BitVec.ofInt 64 outM.g1Dot2) (by
      simp only [outM, vkFilletComputeDihedralCyl, vkFillet_bv64_zero_sub,
        vkFillet_bv64_ofInt_mul]) o21
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o22
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o23
  fsteps_nogrp; ftactic =>
  apply hOk _ hP
  obtain ⟨mA', mB', hu', hdj', hA', hB'⟩ := sep_iff.mp hmFin
  refine sep_iff.mpr ⟨mA', mB', hu', hdj', ?_, hB'⟩
  refine ⟨show 2 < 2 ^ 64 from by decide, hcvxR, hrR, hqR,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, show 1 < 2 ^ 64 from by decide,
    show 0 < 2 ^ 64 from by decide, hA'⟩

/-! ## 7. Function 26 (Export 16): `vkFillet_blend_plane_cyl_torus_wp` -/

public theorem vkFillet_blend_plane_cyl_torus_wp (Γ : Env)
    (hFr : Γ.Has "brep_vkfillet_check_frame" vkFilletCheckFrameSpec) :
    ∀ xs m Q X, vkFilletBlendPlaneCylTorusSpec xs m Q X →
      Func.wp Γ brep_vkfillet_blend_plane_cyl_torus.body xs m Q X := by
  dsimp only [brep_vkfillet_blend_plane_cyl_torus]
  rintro ⟨frPtr, inPtr, outPtr, ⟨⟩⟩ m Q X ⟨fr, inp, R, hm0, hRro, hQ⟩
  have hFrRo := frameRoAt_frame hm0 (fun mR h => (hRro mR h).1)
  have hInRo := pctorInRoAt_frame hm0 (fun mR h => (hRro mR h).2)
  let P := VkFilletPlaneCylTorusValid fr inp
  have hFail : ¬ P → Q (3#64, ()) m := fun hN =>
    hQ 3#64 m (Or.inr rfl) (fail3_iff hN) (fun h => absurd h (by decide)) (fun _ => rfl)
  have hOk : ∀ m', P →
      (VkFilletPlaneCylTorusOutAt outPtr (vkFilletComputePlaneCylTorusV2 fr inp) ⋆ R) m' →
      Q (1#64, ()) m' := fun m' hP hm' =>
    hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩ (fun _ => hm') (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_blend_plane_cyl_torus_body]
  sym =>
  fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hFr; dsimp only [vals, Arg.val, vkFilletCheckFrameSpec]
  refine ⟨fr, hFrRo, fun rcFr _ hIffFr => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rcFr ≠ 1#64) (hIffFr.mpr h.1)
  ftactic =>
  have hfrV : fr.Valid := hIffFr.mp (by assumption)
  rcases hInRo with ⟨hccxR, hccyR, hcczR, hrcR, hcoR, hcpxR, hcpyR, hcpzR,
    hwpxR, hwpyR, hwpzR, hrR, hcvxR,
    lccx, lccy, lccz, lrc, lco, lcpx, lcpy, lcpz, lwpx, lwpy, lwpz, lr, lcvx⟩
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lccx
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lccy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lccz
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lrc
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lco
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcpx
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcpy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcpz
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lwpx
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lwpy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lwpz
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lr
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcvx
  fsteps_nogrp
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hccxR (B := 16384) (by decide)
          (by assumption) h.2.1
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hccyR (B := 16384) (by decide)
          (by assumption) h.2.2.1
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hcczR (B := 16384) (by decide)
          (by assumption) h.2.2.2.1
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hcpxR (B := 16384) (by decide)
          (by assumption) h.2.2.2.2.1
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hcpyR (B := 16384) (by decide)
          (by assumption) h.2.2.2.2.2.1
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hcpzR (B := 16384) (by decide)
          (by assumption) h.2.2.2.2.2.2.1
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hwpxR (B := 128) (by decide)
          (by assumption) ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hwpyR (B := 128) (by decide)
          (by assumption) ⟨h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hwpzR (B := 128) (by decide)
          (by assumption) ⟨h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · ftactic =>
        exact hFail fun h => slt_lo_contra 1#64 hrcR (by assumption) h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · ftactic =>
        exact hFail fun h => slt_hi_contra 16384#64 hrcR
          (by assumption) h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
  · ftactic =>
        exact hFail fun h => slt_lo_contra 1#64 hrR
          (by assumption) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · ftactic =>
        exact hFail fun h => slt_hi_contra 16384#64 hrR
          (by assumption) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
  · ftactic =>
        exact hFail fun h => sign_shift_fail hcoR (by assumption) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · ftactic =>
        exact hFail fun h => sign_zero_fail hcoR (by assumption) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · ftactic =>
        exact hFail fun h => sign_shift_fail hcvxR
          (by assumption) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · ftactic =>
        exact hFail fun h => sign_zero_fail hcvxR
          (by assumption) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · ftactic =>
      exact hFail fun h => by
        have hrcV := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hrV := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hcoV := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hcvxV := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hrmR : vkFilletInI64Range (inp.rCyl - inp.convex * inp.cylOut * inp.radius) := by
          rcases hcoV with h1 | h1 <;> rcases hcvxV with h2 | h2 <;> rw [h1, h2] <;>
            unfold vkFilletV2ValidRadius vkFilletV2CoordBound at hrcV hrV <;>
            unfold vkFilletInI64Range <;> omega
        have hle := vkFillet_bv64_sle_true.mp (by assumption)
        simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub] at hle
        rw [vkFillet_bv64_ofInt_toInt hrmR, vkFillet_bv64_ofInt_toInt hrR] at hle
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  · ftactic =>
      exact hFail fun h => by
        have hrcV := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hrV := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hcoV := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hcvxV := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hrmR : vkFilletInI64Range (inp.rCyl - inp.convex * inp.cylOut * inp.radius) := by
          rcases hcoV with h1 | h1 <;> rcases hcvxV with h2 | h2 <;> rw [h1, h2] <;>
            unfold vkFilletV2ValidRadius vkFilletV2CoordBound at hrcV hrV <;>
            unfold vkFilletInI64Range <;> omega
        have h1 : (32768#64 : BitVec 64).slt
            (BitVec.ofInt 64 (inp.rCyl - inp.convex * inp.cylOut * inp.radius)) = true := by
          simp only [← vkFillet_bv64_ofInt_sub, ← vkFillet_bv64_ofInt_mul]; assumption
        exact slt_hi_contra 32768#64 hrmR h1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  ftactic =>
  rename_i gccx gccy gccz gcpx gcpy gcpz gwpx gwpy gwpz grcl grch grl grh gcoS gcoN gcvxS gcvxN gns
  have hccxB := vkFillet_bv64_shift_ok hccxR (B := 16384) (by decide) gccx
  have hccyB := vkFillet_bv64_shift_ok hccyR (B := 16384) (by decide) gccy
  have hcczB := vkFillet_bv64_shift_ok hcczR (B := 16384) (by decide) gccz
  have hcpxB := vkFillet_bv64_shift_ok hcpxR (B := 16384) (by decide) gcpx
  have hcpyB := vkFillet_bv64_shift_ok hcpyR (B := 16384) (by decide) gcpy
  have hcpzB := vkFillet_bv64_shift_ok hcpzR (B := 16384) (by decide) gcpz
  have hwpxB := vkFillet_bv64_shift_ok hwpxR (B := 128) (by decide) gwpx
  have hwpyB := vkFillet_bv64_shift_ok hwpyR (B := 128) (by decide) gwpy
  have hwpzB := vkFillet_bv64_shift_ok hwpzR (B := 128) (by decide) gwpz
  have hrcOk : vkFilletV2ValidRadius inp.rCyl :=
    ⟨slt_lo_ok 1#64 hrcR grcl, slt_hi_ok 16384#64 hrcR grch⟩
  have hrOk : vkFilletV2ValidRadius inp.radius :=
    ⟨slt_lo_ok 1#64 hrR grl, slt_hi_ok 16384#64 hrR grh⟩
  have hcoOk : vkFilletValidSign inp.cylOut := sign_of_shift_ne0 hcoR gcoS gcoN
  have hcvxOk : vkFilletValidSign inp.convex := sign_of_shift_ne0 hcvxR gcvxS gcvxN
  have hrmR : vkFilletInI64Range (inp.rCyl - inp.convex * inp.cylOut * inp.radius) := by
    rcases hcoOk with h1 | h1 <;> rcases hcvxOk with h2 | h2 <;> rw [h1, h2] <;>
      unfold vkFilletV2ValidRadius vkFilletV2CoordBound at hrcOk hrOk <;>
      unfold vkFilletInI64Range <;> omega
  have hrmBv : BitVec.ofInt 64 inp.rCyl -
      BitVec.ofInt 64 inp.convex * BitVec.ofInt 64 inp.cylOut * BitVec.ofInt 64 inp.radius =
      BitVec.ofInt 64 (inp.rCyl - inp.convex * inp.cylOut * inp.radius) := by
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]
  have hnsOk : inp.radius < inp.rCyl - inp.convex * inp.cylOut * inp.radius := by
    have hgt := vkFillet_bv64_sle_false.mp gns
    rwa [hrmBv, vkFillet_bv64_ofInt_toInt hrmR, vkFillet_bv64_ofInt_toInt hrR] at hgt
  have hrmU : inp.rCyl - inp.convex * inp.cylOut * inp.radius ≤ vkFilletV2RMajMax :=
    slt_hi_ok 32768#64 hrmR (by rw [← hrmBv]; exact hc)
  rcases hFrRo with ⟨hsc64, huxR, huyR, huzR, hvxR, hvyR, hvzR, hwxR, hwyR, hwzR,
    lsc, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz⟩
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lsc
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lux
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 luy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 luz
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lvx
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lvy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lvz
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lwx
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lwy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lwz
  ftactic =>
  let psI := vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz
  have hpsSign : psI = 1 ∨ psI = -1 := by unfold psI vkFilletPlaneSgnOfDot; split <;> simp
  have hpsR : vkFilletInI64Range psI := by
    unfold vkFilletInI64Range; rcases hpsSign with h1 | h1 <;> omega
  have hDotWR := dotW_in_i64 hwpxB hwpyB hwpzB
    ⟨hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hDotBv :
      BitVec.ofInt 64 inp.wpx * BitVec.ofInt 64 fr.wx +
      BitVec.ofInt 64 inp.wpy * BitVec.ofInt 64 fr.wy +
      BitVec.ofInt 64 inp.wpz * BitVec.ofInt 64 fr.wz =
      BitVec.ofInt 64 (inp.wpx * fr.wx + inp.wpy * fr.wy + inp.wpz * fr.wz) := by
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]
  sym =>
  fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := [i64]) (P := fun (psBv, ()) m1 => m = m1 ∧ psBv = BitVec.ofInt 64 psI)
  · rintro _J ⟨psBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
    have hpsWxR : vkFilletInI64Range (psI * fr.wx) := by
      have := hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold vkFilletNormBound at *; rcases hpsSign with h1 | h1 <;> rw [h1] <;>
        unfold vkFilletInI64Range <;> omega
    have hpsWyR : vkFilletInI64Range (psI * fr.wy) := by
      have :=
        hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold vkFilletNormBound at *; rcases hpsSign with h1 | h1 <;> rw [h1] <;>
        unfold vkFilletInI64Range <;> omega
    have hpsWzR : vkFilletInI64Range (psI * fr.wz) := by
      have := hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have := hfrV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold vkFilletNormBound at *; rcases hpsSign with h1 | h1 <;> rw [h1] <;>
        unfold vkFilletInI64Range <;> omega
    sym =>
    fsteps_nogrp
    · ftactic =>
        exact hFail fun h => hc (by
          rw [vkFillet_bv64_ofInt_mul]
          exact congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic =>
        exact hFail fun h => hc (by
          rw [vkFillet_bv64_ofInt_mul]
          exact congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic =>
        exact hFail fun h => hc (by
          rw [vkFillet_bv64_ofInt_mul]
          exact congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    ftactic =>
    rename_i hwxEq hwyEq
    have hwpxE : inp.wpx = psI * fr.wx :=
      (vkFillet_bv64_ofInt_eq_iff hwpxR hpsWxR).mp (by rwa [vkFillet_bv64_ofInt_mul] at hwxEq)
    have hwpyE : inp.wpy = psI * fr.wy :=
      (vkFillet_bv64_ofInt_eq_iff hwpyR hpsWyR).mp (by rwa [vkFillet_bv64_ofInt_mul] at hwyEq)
    have hwpzE : inp.wpz = psI * fr.wz :=
      (vkFillet_bv64_ofInt_eq_iff hwpzR hpsWzR).mp (by rwa [vkFillet_bv64_ofInt_mul] at hc)
    have hP : P := ⟨hfrV, hccxB, hccyB, hcczB, hcpxB, hcpyB, hcpzB,
      hwpxB.1, hwpxB.2, hwpyB.1, hwpyB.2, hwpzB.1, hwpzB.2,
      hrcOk, hrOk, hcoOk, hcvxOk, hnsOk, hrmU, hwpxE, hwpyE, hwpzE⟩
    let outM := vkFilletComputePlaneCylTorusV2 fr inp
    have hOutB := vkFillet_planeCylTorusV2_in_i64 hP
    obtain ⟨mA, mB, hu, hdj, ⟨ws, hwsLen, hArr⟩, hR⟩ := sep_iff.mp hm0
    have hmArr : (array64 outPtr ws ⋆ R) m := sep_iff.mpr ⟨mA, mB, hu, hdj, hArr, hR⟩
    let vs : List (BitVec 64) :=
      [ BitVec.ofNat 64 outM.surfKind, BitVec.ofInt 64 outM.orient, BitVec.ofNat 64 outM.frameScale
      , BitVec.ofInt 64 outM.ux, BitVec.ofInt 64 outM.uy, BitVec.ofInt 64 outM.uz
      , BitVec.ofInt 64 outM.vx, BitVec.ofInt 64 outM.vy, BitVec.ofInt 64 outM.vz
      , BitVec.ofInt 64 outM.wx, BitVec.ofInt 64 outM.wy, BitVec.ofInt 64 outM.wz
      , BitVec.ofInt 64 outM.ctorXNum, BitVec.ofInt 64 outM.ctorYNum
      , BitVec.ofInt 64 outM.ctorZNum, BitVec.ofInt 64 outM.ctorDen
      , BitVec.ofInt 64 outM.o0XNum, BitVec.ofInt 64 outM.o0YNum, BitVec.ofInt 64 outM.o0ZNum
      , BitVec.ofInt 64 outM.rMaj, BitVec.ofInt 64 outM.rMin, BitVec.ofInt 64 outM.rCyl
      , BitVec.ofInt 64 outM.axialOff, BitVec.ofInt 64 outM.planeSgn, BitVec.ofInt 64 outM.cylOut
      , BitVec.ofNat 64 outM.nonSpindle, BitVec.ofNat 64 outM.certOk, BitVec.ofNat 64 outM.pad0 ]
    obtain ⟨hStOk, hmFin⟩ := vkFillet_array64_storeSeq0 (vs := vs) (by simp [vs, hwsLen]) hmArr
    clear hmArr hArr hm0 lccx lccy lccz lrc lco lcpx lcpy lcpz lwpx lwpy lwpz lr lcvx
      lsc lux luy luz lvx lvy lvz lwx lwy lwz
    simp only [vs, vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at hStOk hmFin
    rcases hStOk with ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15,
      o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, _⟩
    have hscE : BitVec.ofNat 64 fr.frameScale = BitVec.ofInt 64 (fr.frameScale : Int) := rfl
    sym =>
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o0
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o1
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o2
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o3
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o4
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o5
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o6
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o7
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o8
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o9
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o10
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o11
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.ctorXNum) (by
        rw [hscE]; simp only [outM, vkFilletComputePlaneCylTorusV2, psI, vkFillet_bv64_zero_sub,
          vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o12
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.ctorYNum) (by
        rw [hscE]; simp only [outM, vkFilletComputePlaneCylTorusV2, psI, vkFillet_bv64_zero_sub,
          vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o13
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.ctorZNum) (by
        rw [hscE]; simp only [outM, vkFilletComputePlaneCylTorusV2, psI, vkFillet_bv64_zero_sub,
          vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o14
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.ctorDen) (by
        rw [hscE]; simp only [outM, vkFilletComputePlaneCylTorusV2, vkFillet_bv64_ofInt_mul]) o15
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.o0XNum) (by
        rw [hscE]; simp only [outM, vkFilletComputePlaneCylTorusV2,
          vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o16
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.o0YNum) (by
        rw [hscE]; simp only [outM, vkFilletComputePlaneCylTorusV2,
          vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o17
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.o0ZNum) (by
        rw [hscE]; simp only [outM, vkFilletComputePlaneCylTorusV2,
          vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]) o18
    fsteps_nogrp; ftactic => apply wp_store64_val (BitVec.ofInt 64 outM.rMaj) hrmBv o19
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o20
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o21
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.axialOff) (by
        simp only [outM, vkFilletComputePlaneCylTorusV2, psI, vkFillet_bv64_zero_sub,
          vkFillet_bv64_ofInt_mul]) o22
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o23
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o24
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o25
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o26
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o27
    fsteps_nogrp; ftactic =>
    apply hOk _ hP
    obtain ⟨mA', mB', hu', hdj', hA', hB'⟩ := sep_iff.mp hmFin
    refine sep_iff.mpr ⟨mA', mB', hu', hdj', ?_, hB'⟩
    exact ⟨show 5 < 2 ^ 64 from by decide, hcvxR, hsc64, huxR, huyR, huzR, hvxR, hvyR, hvzR,
      hwxR, hwyR, hwzR,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      hrmR, hrR, hrcR, ⟨by omega, by omega⟩, hpsR, hcoR,
      show 1 < 2 ^ 64 from by decide, show 1 < 2 ^ 64 from by decide,
      show 0 < 2 ^ 64 from by decide, hA'⟩
  · intro J hJ
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : inp.wpx * fr.wx + inp.wpy * fr.wy + inp.wpz * fr.wz < 0 := by
          have := vkFillet_bv64_slt_true.mp hc
          have h0 : (0 : BitVec 64).toInt = 0 := rfl
          rw [hDotBv, vkFillet_bv64_ofInt_toInt hDotWR, h0] at this; exact this
        refine ⟨rfl, ?_⟩; unfold psI vkFilletPlaneSgnOfDot; simp only [hlt, ↓reduceIte]; rfl
    · ftactic =>
        have hge : ¬ inp.wpx * fr.wx + inp.wpy * fr.wy + inp.wpz * fr.wz < 0 := by
          have := vkFillet_bv64_slt_false.mp hc
          have h0 : (0 : BitVec 64).toInt = 0 := rfl
          rw [hDotBv, vkFillet_bv64_ofInt_toInt hDotWR, h0] at this; omega
        refine ⟨rfl, ?_⟩; unfold psI vkFilletPlaneSgnOfDot; simp only [hge, ↓reduceIte]; rfl

/-! ## 8. Function 27 (Export 17): `vkFillet_blend_corner_sphere_general_wp` -/

public theorem vkFillet_blend_corner_sphere_general_wp (Γ : Env)
    (hQN : Γ.Has "brep_vkfillet_check_qnorm" vkFilletCheckQNormSpec) :
    ∀ xs m Q X, vkFilletBlendCornerSphereGeneralSpec xs m Q X →
      Func.wp Γ brep_vkfillet_blend_corner_sphere_general.body xs m Q X := by
  dsimp only [brep_vkfillet_blend_corner_sphere_general]
  rintro ⟨inPtr, outPtr, ⟨⟩⟩ m Q X ⟨inp, R, hm0, hRro, hQ⟩
  have hInRo := csphInRoAt_frame hm0 hRro
  rcases hInRo with ⟨hp0xR, hp0yR, hp0zR, hn1xR, hn1yR, hn1zR, hs1R, hn2xR, hn2yR, hn2zR, hs2R,
    hn3xR, hn3yR, hn3zR, hs3R, hqR, hrR, hcvxR,
    lp0x, lp0y, lp0z, ln1x, ln1y, ln1z, ls1, ln2x, ln2y, ln2z, ls2,
    ln3x, ln3y, ln3z, ls3, lq, lr, lcvx⟩
  let P := VkFilletCornerSphereInValid inp
  have hFail : ¬ P → Q (3#64, ()) m := fun hN =>
    hQ 3#64 m (Or.inr rfl) (fail3_iff hN) (fun h => absurd h (by decide)) (fun _ => rfl)
  have hOk : ∀ m', P →
      (VkFilletCornerSphereOutAt outPtr (vkFilletComputeCornerSphereGeneral inp) ⋆ R) m' →
      Q (1#64, ()) m' := fun m' hP hm' =>
    hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩ (fun _ => hm') (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_blend_corner_sphere_general_body]
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lp0x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lp0y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lp0z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln1x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln1y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln1z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ls1
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln2x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln2y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln2z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ls2
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln3x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln3y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ln3z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ls3
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lq
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lr
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcvx
  fsteps_nogrp
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hp0xR (B := 16384) (by decide)
          (by assumption) h.1
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hp0yR (B := 16384) (by decide)
          (by assumption) h.2.1
  · ftactic =>
        exact hFail fun h => vkFillet_bv64_shift_fail hp0zR (B := 16384) (by decide)
          (by assumption) h.2.2.1
  ftactic =>
  rename_i gp0x gp0y
  have hp0xB := vkFillet_bv64_shift_ok hp0xR (B := 16384) (by decide) gp0x
  have hp0yB := vkFillet_bv64_shift_ok hp0yR (B := 16384) (by decide) gp0y
  have hp0zB := vkFillet_bv64_shift_ok hp0zR (B := 16384) (by decide) hc
  apply wp_call_of_spec; apply hQN; dsimp only [vals, Arg.val, vkFilletCheckQNormSpec]
  intro rc1 _ hIff1
  rw [vkFillet_bv64_ofInt_toInt hn1xR, vkFillet_bv64_ofInt_toInt hn1yR,
      vkFillet_bv64_ofInt_toInt hn1zR, vkFillet_bv64_ofInt_toInt hs1R,
      vkFillet_bv64_ofInt_toInt hqR] at hIff1
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc1 ≠ 1#64) (hIff1.mpr h.2.2.2.1)
  ftactic =>
  have hqn1 : VkFilletQNormValid inp.n1x inp.n1y inp.n1z inp.s1 inp.normQ :=
    hIff1.mp (by assumption)
  apply wp_call_of_spec; apply hQN; dsimp only [vals, Arg.val, vkFilletCheckQNormSpec]
  intro rc2 _ hIff2
  rw [vkFillet_bv64_ofInt_toInt hn2xR, vkFillet_bv64_ofInt_toInt hn2yR,
      vkFillet_bv64_ofInt_toInt hn2zR, vkFillet_bv64_ofInt_toInt hs2R,
      vkFillet_bv64_ofInt_toInt hqR] at hIff2
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc2 ≠ 1#64) (hIff2.mpr h.2.2.2.2.1)
  ftactic =>
  have hqn2 : VkFilletQNormValid inp.n2x inp.n2y inp.n2z inp.s2 inp.normQ :=
    hIff2.mp (by assumption)
  apply wp_call_of_spec; apply hQN; dsimp only [vals, Arg.val, vkFilletCheckQNormSpec]
  intro rc3 _ hIff3
  rw [vkFillet_bv64_ofInt_toInt hn3xR, vkFillet_bv64_ofInt_toInt hn3yR,
      vkFillet_bv64_ofInt_toInt hn3zR, vkFillet_bv64_ofInt_toInt hs3R,
      vkFillet_bv64_ofInt_toInt hqR] at hIff3
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc3 ≠ 1#64) (hIff3.mpr h.2.2.2.2.2.1)
  · ftactic => exact hFail fun h => slt_lo_contra 1#64 hrR (by assumption) h.2.2.2.2.2.2.1.1
  · ftactic => exact hFail fun h => slt_hi_contra 16384#64 hrR (by assumption) h.2.2.2.2.2.2.1.2
  · ftactic => exact hFail fun h => sign_shift_fail hcvxR (by assumption) h.2.2.2.2.2.2.2.1
  · ftactic => exact hFail fun h => sign_zero_fail hcvxR (by assumption) h.2.2.2.2.2.2.2.1
  · ftactic =>
      have hqn3 : VkFilletQNormValid inp.n3x inp.n3y inp.n3z inp.s3 inp.normQ :=
        hIff3.mp (by assumption)
      have hDetR := det3_in_i64_of_qnorms hqn1 hqn2 hqn3
      exact hFail fun h => by
        have h0 : BitVec.ofInt 64 (vkFilletCornerSphereDet inp) = BitVec.ofInt 64 0 := by
          unfold vkFilletCornerSphereDet
          simp only [← vkFillet_bv64_ofInt_mul, ← vkFillet_bv64_ofInt_sub,
            ← vkFillet_bv64_ofInt_add]
          assumption
        exact h.2.2.2.2.2.2.2.2 ((vkFillet_bv64_ofInt_eq_iff hDetR ⟨by decide, by decide⟩).mp h0)
  ftactic =>
  rename_i _ hrc3 hrl hrh hcvxS hcvxN
  have hqn3 : VkFilletQNormValid inp.n3x inp.n3y inp.n3z inp.s3 inp.normQ := hIff3.mp hrc3
  have hrOk : vkFilletV2ValidRadius inp.radius :=
    ⟨slt_lo_ok 1#64 hrR hrl, slt_hi_ok 16384#64 hrR hrh⟩
  have hcvxOk : vkFilletValidSign inp.convex := sign_of_shift_ne0 hcvxR hcvxS hcvxN
  have hDetR := det3_in_i64_of_qnorms hqn1 hqn2 hqn3
  have hDetBv :
      BitVec.ofInt 64 inp.n1x *
        (BitVec.ofInt 64 inp.n2y * BitVec.ofInt 64 inp.n3z -
         BitVec.ofInt 64 inp.n2z * BitVec.ofInt 64 inp.n3y) +
      BitVec.ofInt 64 inp.n1y *
        (BitVec.ofInt 64 inp.n2z * BitVec.ofInt 64 inp.n3x -
         BitVec.ofInt 64 inp.n2x * BitVec.ofInt 64 inp.n3z) +
      BitVec.ofInt 64 inp.n1z *
        (BitVec.ofInt 64 inp.n2x * BitVec.ofInt 64 inp.n3y -
         BitVec.ofInt 64 inp.n2y * BitVec.ofInt 64 inp.n3x) =
      BitVec.ofInt 64 (vkFilletCornerSphereDet inp) := by
    simp only [vkFilletCornerSphereDet, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub,
      vkFillet_bv64_ofInt_add]
  have hDetNe : vkFilletCornerSphereDet inp ≠ 0 := fun h0 => by
    have : BitVec.ofInt 64 (vkFilletCornerSphereDet inp) = 0#64 := h0 ▸ rfl
    rw [← hDetBv] at this; exact absurd this hc
  have hP : P := ⟨hp0xB, hp0yB, hp0zB, hqn1, hqn2, hqn3, hrOk, hcvxOk, hDetNe⟩
  let outM := vkFilletComputeCornerSphereGeneral inp
  have hOutB := vkFillet_cornerSphereGeneral_in_i64 hP
  obtain ⟨mA, mB, hu, hdj, ⟨ws, hwsLen, hArr⟩, hR⟩ := sep_iff.mp hm0
  have hmArr : (array64 outPtr ws ⋆ R) m := sep_iff.mpr ⟨mA, mB, hu, hdj, hArr, hR⟩
  let vs : List (BitVec 64) :=
    [ BitVec.ofNat 64 outM.surfKind, BitVec.ofInt 64 outM.orient, BitVec.ofInt 64 outM.radius
    , BitVec.ofInt 64 outM.normQ, BitVec.ofInt 64 outM.rSq, BitVec.ofInt 64 outM.denom
    , BitVec.ofInt 64 outM.cx, BitVec.ofInt 64 outM.cy, BitVec.ofInt 64 outM.cz
    , BitVec.ofInt 64 outM.p1x, BitVec.ofInt 64 outM.p1y, BitVec.ofInt 64 outM.p1z
    , BitVec.ofInt 64 outM.p1Denom, BitVec.ofInt 64 outM.p2x, BitVec.ofInt 64 outM.p2y
    , BitVec.ofInt 64 outM.p2z, BitVec.ofInt 64 outM.p2Denom, BitVec.ofInt 64 outM.p3x
    , BitVec.ofInt 64 outM.p3y, BitVec.ofInt 64 outM.p3z, BitVec.ofInt 64 outM.p3Denom
    , BitVec.ofInt 64 outM.detRaw, BitVec.ofNat 64 outM.certOk, BitVec.ofNat 64 outM.pad0 ]
  obtain ⟨hStOk, hmFin⟩ := vkFillet_array64_storeSeq0 (vs := vs) (by simp [vs, hwsLen]) hmArr
  clear hmArr hArr hm0 lp0x lp0y lp0z ln1x ln1y ln1z ls1 ln2x ln2y ln2z ls2
    ln3x ln3y ln3z ls3 lq lr lcvx
  simp only [vs, vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at hStOk hmFin
  rcases hStOk with ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11,
    o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, _⟩
  sym =>
  fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := [i64, i64, i64, i64])
    (P := fun (dBv, cxBv, cyBv, czBv, ()) m1 => m = m1 ∧
      dBv = BitVec.ofInt 64 outM.denom ∧ cxBv = BitVec.ofInt 64 outM.cx ∧
      cyBv = BitVec.ofInt 64 outM.cy ∧ czBv = BitVec.ofInt 64 outM.cz)
  · rintro _J ⟨dBv, cxBv, cyBv, czBv, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl, rfl, rfl⟩
    sym =>
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o0
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o1
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o2
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o3
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.rSq) (by
        simp only [outM, vkFilletComputeCornerSphereGeneral, vkFillet_bv64_ofInt_mul]) o4
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o5
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o6
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o7
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o8
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.p1x) (by
        simp only [outM, vkFilletComputeCornerSphereGeneral, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]) o9
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.p1y) (by
        simp only [outM, vkFilletComputeCornerSphereGeneral, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]) o10
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.p1z) (by
        simp only [outM, vkFilletComputeCornerSphereGeneral, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]) o11
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.p1Denom) (by
        simp only [outM, vkFilletComputeCornerSphereGeneral, vkFillet_bv64_ofInt_mul]) o12
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.p2x) (by
        simp only [outM, vkFilletComputeCornerSphereGeneral, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]) o13
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.p2y) (by
        simp only [outM, vkFilletComputeCornerSphereGeneral, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]) o14
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.p2z) (by
        simp only [outM, vkFilletComputeCornerSphereGeneral, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]) o15
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.p2Denom) (by
        simp only [outM, vkFilletComputeCornerSphereGeneral, vkFillet_bv64_ofInt_mul]) o16
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.p3x) (by
        simp only [outM, vkFilletComputeCornerSphereGeneral, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]) o17
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.p3y) (by
        simp only [outM, vkFilletComputeCornerSphereGeneral, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]) o18
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.p3z) (by
        simp only [outM, vkFilletComputeCornerSphereGeneral, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]) o19
    fsteps_nogrp; ftactic =>
      apply wp_store64_val (BitVec.ofInt 64 outM.p3Denom) (by
        simp only [outM, vkFilletComputeCornerSphereGeneral, vkFillet_bv64_ofInt_mul]) o20
    fsteps_nogrp; ftactic => apply wp_store64_val (BitVec.ofInt 64 outM.detRaw) hDetBv o21
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o22
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o23
    fsteps_nogrp; ftactic =>
    apply hOk _ hP
    obtain ⟨mA', mB', hu', hdj', hA', hB'⟩ := sep_iff.mp hmFin
    refine sep_iff.mpr ⟨mA', mB', hu', hdj', ?_, hB'⟩
    refine ⟨show 4 < 2 ^ 64 from by decide, hcvxR, hrR, hqR,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, show 1 < 2 ^ 64 from by decide,
      show 0 < 2 ^ 64 from by decide, hA'⟩
  · intro J hJ
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : vkFilletCornerSphereDet inp < 0 := by
          have := vkFillet_bv64_slt_true.mp hc
          have h0 : (0 : BitVec 64).toInt = 0 := rfl
          rw [hDetBv, vkFillet_bv64_ofInt_toInt hDetR, h0] at this; exact this
        unfold vkFilletCornerSphereDet at hlt
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
          simp only [outM, vkFilletComputeCornerSphereGeneral, hlt, ↓reduceIte,
            vkFillet_bv64_zero_sub, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub,
            vkFillet_bv64_ofInt_add]
    · ftactic =>
        have hge : ¬ vkFilletCornerSphereDet inp < 0 := by
          have := vkFillet_bv64_slt_false.mp hc
          have h0 : (0 : BitVec 64).toInt = 0 := rfl
          rw [hDetBv, vkFillet_bv64_ofInt_toInt hDetR, h0] at this; omega
        unfold vkFilletCornerSphereDet at hge
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
          simp only [outM, vkFilletComputeCornerSphereGeneral, hge, ↓reduceIte,
            vkFillet_bv64_zero_sub, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub,
            vkFillet_bv64_ofInt_add]

#assert_std3 vkFillet_check_qnorm_wp
#assert_std3 vkFillet_check_frame_wp
#assert_std3 vkFillet_chamfer_dihedral_plane_wp
#assert_std3 vkFillet_chamfer_cyl_countersink_wp
#assert_std3 vkFillet_blend_dihedral_cyl_wp
#assert_std3 vkFillet_blend_plane_cyl_torus_wp
#assert_std3 vkFillet_blend_corner_sphere_general_wp

end LeanQbe.T.Examples.BRep.Proofs
