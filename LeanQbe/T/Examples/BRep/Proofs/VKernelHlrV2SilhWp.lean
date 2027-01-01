/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelHlr
public import LeanQbe.T.Examples.BRep.Spec.VKernelHlr
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrV2Math
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrV2Wp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10 Curved Analytic Silhouette WP Proof (`BRep/Proofs/VKernelHlrV2SilhWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`) WP proof for export 18:
`brep_vkhlr_curved_silhouette_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelHlr
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

private theorem vkHlr_v2_array64_sixteen_eq (p w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14
  w15 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
       cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆
         cell64 (p + 56#64) w7 ⋆
       cell64 (p + 64#64) w8 ⋆ cell64 (p + 72#64) w9 ⋆ cell64 (p + 80#64) w10 ⋆
         cell64 (p + 88#64) w11 ⋆
       cell64 (p + 96#64) w12 ⋆ cell64 (p + 104#64) w13 ⋆ cell64 (p + 112#64) w14 ⋆
         cell64 (p + 120#64) w15) := by
  simp only [array64, sep_emp]; sep_perm!

private theorem vkHlr_store_curvedSilhOutSlot {p : BitVec 64} (o : VkHlrCurvedSilhOutModel)
    (h0 : o.silhKind < 2 ^ 64) (h1 : o.nGen < 2 ^ 64)
    (h2 : vkHlrInI64 o.gx) (h3 : vkHlrInI64 o.gy) (h4 : vkHlrInI64 o.gz)
    (h5 : vkHlrInI64 o.du) (h6 : vkHlrInI64 o.dv) (h7 : vkHlrInI64 o.dw)
    (h8 : o.rhoDSq < 2 ^ 64) (h9 : vkHlrInI64 o.rOuter) (h10 : vkHlrInI64 o.rInner)
    (h11 : vkHlrInI64 o.planeNx) (h12 : vkHlrInI64 o.planeNy) (h13 : vkHlrInI64 o.planeNz)
    (h14 : o.frameScale < 2 ^ 64) (h15 : o.pad < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkHlrCurvedSilhOutSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 o.silhKind)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 o.nGen)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 o.gx)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 o.gy)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofInt 64 o.gz)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofInt 64 o.du)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofInt 64 o.dv)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofInt 64 o.dw)
    let m9 := storeMem m8 i64 (p + 64#64) (BitVec.ofNat 64 o.rhoDSq)
    let m10 := storeMem m9 i64 (p + 72#64) (BitVec.ofInt 64 o.rOuter)
    let m11 := storeMem m10 i64 (p + 80#64) (BitVec.ofInt 64 o.rInner)
    let m12 := storeMem m11 i64 (p + 88#64) (BitVec.ofInt 64 o.planeNx)
    let m13 := storeMem m12 i64 (p + 96#64) (BitVec.ofInt 64 o.planeNy)
    let m14 := storeMem m13 i64 (p + 104#64) (BitVec.ofInt 64 o.planeNz)
    let m15 := storeMem m14 i64 (p + 112#64) (BitVec.ofNat 64 o.frameScale)
    let m16 := storeMem m15 i64 (p + 120#64) (BitVec.ofNat 64 o.pad)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ storeOk m8 i64 (p + 64#64) ∧
    storeOk m9 i64 (p + 72#64) ∧ storeOk m10 i64 (p + 80#64) ∧ storeOk m11 i64 (p + 88#64) ∧
    storeOk m12 i64 (p + 96#64) ∧ storeOk m13 i64 (p + 104#64) ∧ storeOk m14 i64 (p + 112#64) ∧
    storeOk m15 i64 (p + 120#64) ∧
    (∃ Q14 : Mem 64 → Prop, (Q14 ⋆ R) m14) ∧
    (VkHlrCurvedSilhOutAt p o ⋆ R) m16 := by
  dsimp only
  obtain ⟨ma, mb, hU, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15], _, harr =>
    rw [vkHlr_v2_array64_sixteen_eq] at harr
    have hInit : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7 ⋆ cell64 (p + 64#64) w8 ⋆
        cell64 (p + 72#64) w9 ⋆ cell64 (p + 80#64) w10 ⋆ cell64 (p + 88#64) w11 ⋆
        cell64 (p + 96#64) w12 ⋆ cell64 (p + 104#64) w13 ⋆ cell64 (p + 112#64) w14 ⋆
        cell64 (p + 120#64) w15) ⋆ R) m := sep_iff.mpr ⟨ma, mb, hU, hdj, harr, hmb⟩
    let bi := BitVec.ofInt 64; let bn := BitVec.ofNat 64
    obtain ⟨ok0, m1⟩ := store_cell64 (bn o.silhKind) (fperm% hInit : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (bn o.nGen) (fperm% m1 : (cell64 (p + 8#64) _ ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (bi o.gx) (fperm% m2 : (cell64 (p + 16#64) _ ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (bi o.gy) (fperm% m3 : (cell64 (p + 24#64) _ ⋆ _) _)
    obtain ⟨ok4, m5⟩ := store_cell64 (bi o.gz) (fperm% m4 : (cell64 (p + 32#64) _ ⋆ _) _)
    obtain ⟨ok5, m6⟩ := store_cell64 (bi o.du) (fperm% m5 : (cell64 (p + 40#64) _ ⋆ _) _)
    obtain ⟨ok6, m7⟩ := store_cell64 (bi o.dv) (fperm% m6 : (cell64 (p + 48#64) _ ⋆ _) _)
    obtain ⟨ok7, m8⟩ := store_cell64 (bi o.dw) (fperm% m7 : (cell64 (p + 56#64) _ ⋆ _) _)
    obtain ⟨ok8, m9⟩ := store_cell64 (bn o.rhoDSq) (fperm% m8 : (cell64 (p + 64#64) _ ⋆ _) _)
    obtain ⟨ok9, m10⟩ := store_cell64 (bi o.rOuter) (fperm% m9 : (cell64 (p + 72#64) _ ⋆ _) _)
    obtain ⟨ok10, m11⟩ := store_cell64 (bi o.rInner) (fperm% m10 : (cell64 (p + 80#64) _ ⋆ _) _)
    obtain ⟨ok11, m12⟩ := store_cell64 (bi o.planeNx) (fperm% m11 : (cell64 (p + 88#64) _ ⋆ _) _)
    obtain ⟨ok12, m13⟩ := store_cell64 (bi o.planeNy) (fperm% m12 : (cell64 (p + 96#64) _ ⋆ _) _)
    obtain ⟨ok13, m14⟩ := store_cell64 (bi o.planeNz) (fperm% m13 : (cell64 (p + 104#64) _ ⋆ _) _)
    obtain ⟨ok14, m15⟩ := store_cell64 (bn o.frameScale) (fperm% m14 : (cell64 (p + 112#64) _ ⋆
      _) _)
    obtain ⟨ok15, m16⟩ := store_cell64 (bn o.pad) (fperm% m15 : (cell64 (p + 120#64) _ ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15,
      ⟨_, by fperm m14⟩, ?_⟩
    obtain ⟨mA, mB, hU', hdj', hA', hB'⟩ := sep_iff.mp (by
      show ((cell64 p (bn o.silhKind) ⋆ cell64 (p + 8#64) (bn o.nGen) ⋆
        cell64 (p + 16#64) (bi o.gx) ⋆ cell64 (p + 24#64) (bi o.gy) ⋆
        cell64 (p + 32#64) (bi o.gz) ⋆ cell64 (p + 40#64) (bi o.du) ⋆
        cell64 (p + 48#64) (bi o.dv) ⋆ cell64 (p + 56#64) (bi o.dw) ⋆
        cell64 (p + 64#64) (bn o.rhoDSq) ⋆ cell64 (p + 72#64) (bi o.rOuter) ⋆
        cell64 (p + 80#64) (bi o.rInner) ⋆ cell64 (p + 88#64) (bi o.planeNx) ⋆
        cell64 (p + 96#64) (bi o.planeNy) ⋆ cell64 (p + 104#64) (bi o.planeNz) ⋆
        cell64 (p + 112#64) (bn o.frameScale) ⋆ cell64 (p + 120#64) (bn o.pad)) ⋆ R) _
      exact fperm% m16)
    exact sep_iff.mpr ⟨mA, mB, hU', hdj',
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
       by rw [vkHlr_v2_array64_sixteen_eq]; exact hA'⟩, hB'⟩

private theorem vkHlr_v2_curvedSilh_bounds {d : VkHlrPt3Model} {s : VkHlrSurfModel}
    (hOk : VkHlrCurvedSilhOk d s) :
    let o := vkHlrComputeCurvedSilh d s
    o.silhKind < 2 ^ 64 ∧ o.nGen < 2 ^ 64 ∧
    vkHlrInI64 o.gx ∧ vkHlrInI64 o.gy ∧ vkHlrInI64 o.gz ∧
    vkHlrInI64 o.du ∧ vkHlrInI64 o.dv ∧ vkHlrInI64 o.dw ∧
    o.rhoDSq < 2 ^ 64 ∧ vkHlrInI64 o.rOuter ∧ vkHlrInI64 o.rInner ∧
    vkHlrInI64 o.planeNx ∧ vkHlrInI64 o.planeNy ∧ vkHlrInI64 o.planeNz ∧
    o.frameScale < 2 ^ 64 ∧ o.pad < 2 ^ 64 ∧
    0 ≤ o.du * o.du + o.dv * o.dv ∧ o.du * o.du + o.dv * o.dv < 2 ^ 64 ∧
    0 ≤ s.r1 * s.r1 ∧ s.r1 * s.r1 < 2 ^ 64 ∧
    0 ≤ s.r2 * s.r2 ∧ s.r2 * s.r2 < 2 ^ 64 ∧
    0 ≤ o.dw * o.dw ∧ o.dw * o.dw < 2 ^ 64 := by
  intro o
  rcases hOk with ⟨hS, _, hdx1, hdx2, hdy1, hdy2, hdz1, hdz2, _⟩
  unfold VkHlrSurfV2Valid vkHlrV2DirBound vkHlrV2RadMax vkHlrV2ScaleMax at hS
  unfold vkHlrV2DirBound at hdx1 hdx2 hdy1 hdy2 hdz1 hdz2
  have hdx : -64 ≤ d.x ∧ d.x ≤ 64 := ⟨hdx1, hdx2⟩
  have hdy : -64 ≤ d.y ∧ d.y ≤ 64 := ⟨hdy1, hdy2⟩
  have hdz : -64 ≤ d.z ∧ d.z ≤ 64 := ⟨hdz1, hdz2⟩
  have hux : -64 ≤ s.ux ∧ s.ux ≤ 64 := ⟨hS.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have huy : -64 ≤ s.uy ∧
    s.uy ≤ 64 := ⟨hS.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have huz : -64 ≤ s.uz ∧
    s.uz ≤ 64 := ⟨hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hvx : -64 ≤ s.vx ∧
    s.vx ≤ 64 := ⟨hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hvy : -64 ≤ s.vy ∧
    s.vy ≤ 64 := ⟨hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hvz : -64 ≤ s.vz ∧
    s.vz ≤ 64 := ⟨hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hwx : -64 ≤ s.wx ∧
    s.wx ≤ 64 := ⟨hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hwy : -64 ≤ s.wy ∧
    s.wy ≤ 64 := ⟨hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hwz : -64 ≤ s.wz ∧
    s.wz ≤ 64 := ⟨hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hr1 : 0 ≤ s.r1 ∧
    s.r1 ≤ 256 := ⟨hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hr2 : 0 ≤ s.r2 ∧ s.r2 ≤ 256 := by
    rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, h1, h2, _⟩
    exact ⟨h1, h2⟩
  have hSc : s.frameScale ≤ 64 := hS.2.2.2.1
  have hduB : -12288 ≤ o.du ∧ o.du ≤ 12288 := by
    have a1 := vkHlr_v2_prod2_bnd hdx hux; have a2 := vkHlr_v2_prod2_bnd hdy huy; have a3 :=
      vkHlr_v2_prod2_bnd hdz huz
    dsimp only [o, vkHlrComputeCurvedSilh]; omega
  have hdvB : -12288 ≤ o.dv ∧ o.dv ≤ 12288 := by
    have a1 := vkHlr_v2_prod2_bnd hdx hvx; have a2 := vkHlr_v2_prod2_bnd hdy hvy; have a3 :=
      vkHlr_v2_prod2_bnd hdz hvz
    dsimp only [o, vkHlrComputeCurvedSilh]; omega
  have hdwB : -12288 ≤ o.dw ∧ o.dw ≤ 12288 := by
    have a1 := vkHlr_v2_prod2_bnd hdx hwx; have a2 := vkHlr_v2_prod2_bnd hdy hwy; have a3 :=
      vkHlr_v2_prod2_bnd hdz hwz
    dsimp only [o, vkHlrComputeCurvedSilh]; omega
  have hgxB : -8192 ≤ o.gx ∧ o.gx ≤ 8192 := by
    have a1 := vkHlr_v2_prod2_bnd hwy hdz; have a2 := vkHlr_v2_prod2_bnd hwz hdy
    dsimp only [o, vkHlrComputeCurvedSilh]; omega
  have hgyB : -8192 ≤ o.gy ∧ o.gy ≤ 8192 := by
    have a1 := vkHlr_v2_prod2_bnd hwz hdx; have a2 := vkHlr_v2_prod2_bnd hwx hdz
    dsimp only [o, vkHlrComputeCurvedSilh]; omega
  have hgzB : -8192 ≤ o.gz ∧ o.gz ≤ 8192 := by
    have a1 := vkHlr_v2_prod2_bnd hwx hdy; have a2 := vkHlr_v2_prod2_bnd hwy hdx
    dsimp only [o, vkHlrComputeCurvedSilh]; omega
  have hsq : ∀ v : Int, -12288 ≤ v ∧ v ≤ 12288 → 0 ≤ v * v ∧ v * v ≤ 150994944 := fun v hv => by
    by_cases h0 : 0 ≤ v
    · exact ⟨Int.mul_nonneg h0 h0, Int.mul_le_mul hv.2 hv.2 h0 (by decide)⟩
    have hn : 0 ≤ -v := by omega
    have h1 := Int.mul_nonneg hn hn; have h2 := Int.mul_le_mul (show -v ≤
      12288 by omega) (show -v ≤ 12288 by omega) hn (by decide)
    rw [Int.neg_mul_neg] at h1 h2; exact ⟨h1, h2⟩
  have hdu2 := hsq o.du hduB; have hdv2 := hsq o.dv hdvB; have hdw2 := hsq o.dw hdwB
  have hr12 : 0 ≤ s.r1 * s.r1 ∧ s.r1 * s.r1 ≤ 65536 :=
    ⟨Int.mul_nonneg hr1.1 hr1.1, Int.mul_le_mul hr1.2 hr1.2 hr1.1 (by decide)⟩
  have hr22 : 0 ≤ s.r2 * s.r2 ∧ s.r2 * s.r2 ≤ 65536 :=
    ⟨Int.mul_nonneg hr2.1 hr2.1, Int.mul_le_mul hr2.2 hr2.2 hr2.1 (by decide)⟩
  refine ⟨?_, ?_, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · dsimp only [o, vkHlrComputeCurvedSilh]
    unfold vkHlrSilhCylLines vkHlrSilhEndOn vkHlrSilhConeLines vkHlrSilhSphereCircle
      vkHlrSilhTorusAxial vkHlrSilhTorusGeneral
    by_cases h1 : s.kind = vkHlrSurfCylinder
    · rw [ite_eq_left h1]; split <;> omega
    rw [ite_eq_right h1]; by_cases h2 : s.kind = vkHlrSurfCone
    · rw [ite_eq_left h2]; omega
    rw [ite_eq_right h2]; by_cases h3 : s.kind = vkHlrSurfSphere
    · rw [ite_eq_left h3]; omega
    rw [ite_eq_right h3]; split <;> omega
  · dsimp only [o, vkHlrComputeCurvedSilh]
    by_cases h1 : s.kind = vkHlrSurfCylinder
    · rw [ite_eq_left h1]; split <;> (simp only; omega)
    rw [ite_eq_right h1]; by_cases h2 : s.kind = vkHlrSurfCone
    · rw [ite_eq_left h2]; simp only; split <;> (try omega); split <;> omega
    rw [ite_eq_right h2]; by_cases h3 : s.kind = vkHlrSurfSphere
    · rw [ite_eq_left h3]; simp only; omega
    rw [ite_eq_right h3]; split <;> (simp only; omega)
  · dsimp only [o, vkHlrComputeCurvedSilh] at hdu2 hdv2 ⊢; omega
  · dsimp only [o, vkHlrComputeCurvedSilh]; unfold vkHlrInI64; repeat (split <;> (try omega))
  · dsimp only [o, vkHlrComputeCurvedSilh]; unfold vkHlrInI64; repeat (split <;> (try omega))
  · dsimp only [o, vkHlrComputeCurvedSilh]; unfold vkHlrInI64; repeat (split <;> (try omega))
  · dsimp only [o, vkHlrComputeCurvedSilh]; unfold vkHlrInI64; repeat (split <;> (try omega))
  · dsimp only [o, vkHlrComputeCurvedSilh]; unfold vkHlrInI64; repeat (split <;> (try omega))
  · dsimp only [o, vkHlrComputeCurvedSilh]; omega
  dsimp only [o, vkHlrComputeCurvedSilh]; decide

/-- 22 [EXPORT 18]. WP proof for `brep_vkhlr_curved_silhouette`. -/
public theorem brep_vkhlr_curved_silhouette_wp (Γ : Env)
    (hChk : Γ.Has "brep_vkhlr_check_surf_v2" brepVkHlrCheckSurfV2Spec)
    (hCmp : Γ.Has "brep_vkhlr_cmp_mul_u64" brepVkHlrCmpMulU64Spec) :
    ∀ xs m Q X, brepVkHlrCurvedSilhouetteSpec xs m Q X →
      Func.wp Γ brep_vkhlr_curved_silhouette.body xs m Q X := by
  dsimp only [brep_vkhlr_curved_silhouette]
  rintro ⟨dPtr, sPtr, outPtr, ⟨⟩⟩ m Q X ⟨d, s, R, hm, hRoR, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hdRo : VkHlrPt3RoAt dPtr d m :=
    vkHlr_pt3RoAt_frame hm (fun mR h => (hRoR mR h).1)
  have hsRo : VkHlrSurfRoAt sPtr s m :=
    vkHlr_surfRoAt_frame hm (fun mR h => (hRoR mR h).2)
  rcases hdRo with ⟨hdxI, hdyI, hdzI, _, ldx, ldy, ldz, _⟩
  rcases hsRo with ⟨hSI, _, lKind, lSc, _, _, _, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1,
    lr2⟩
  have hKindLt := hSI.2.1
  have hKindN : (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind)).toNat = s.kind :=
    vkHlr_v2_zext32_toNat hKindLt
  have hFail6 : VkHlrHoldQ (∀ (hBad : ¬ VkHlrCurvedSilhOk d s), Q (6, ()) m) :=
    ⟨fun hBad => hQ.val 6#64 m (Or.inr rfl) (vkHlr_v2_fail6_iff hBad)
      (fun h => absurd h (by decide)) (fun _ => hm)⟩
  dsimp only [Func.wp, brep_vkhlr_curved_silhouette_body]
  apply wp_call_of_spec; apply hChk; dsimp only [vals, Arg.val, brepVkHlrCheckSurfV2Spec]
  refine ⟨s, vkHlr_surfRoAt_frame hm (fun mR h => (hRoR mR h).2), fun rc hRc hIff => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail6.val fun hOk => hc (hIff.mpr hOk.1)
    ftactic =>
      have hSurfOk : VkHlrSurfV2Valid s := hIff.mp hc
      sym =>
        fsteps_nogrp; ftactic => apply vkHlr_wp_load32 lKind
        fsteps_nogrp
        · ftactic =>
            have hk0 : s.kind = vkHlrSurfPlane := by
              have h1 := congrArg BitVec.toNat hc
              change (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind)).toNat = 0 at h1
              rw [hKindN] at h1; exact h1
            exact hFail6.val fun hOk => hOk.2.1 hk0
        ftactic =>
          have hkNe0 : s.kind ≠ vkHlrSurfPlane := fun h0 =>
            hc (BitVec.eq_of_toNat_eq (by
              change (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind)).toNat = 0
              rw [hKindN, h0]; rfl))
          sym =>
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ldx
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ldy
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 ldz
            fsteps_nogrp
            · ftactic => exact hFail6.val fun hOk =>
                vkHlr_v2_range_fail hdxI (B := 64) (S := 128) (by decide) rfl hc ⟨hOk.2.2.1,
                  hOk.2.2.2.1⟩
            · ftactic => exact hFail6.val fun hOk =>
                vkHlr_v2_range_fail hdyI (B := 64) (S := 128) (by decide) rfl hc ⟨hOk.2.2.2.2.1,
                  hOk.2.2.2.2.2.1⟩
            · ftactic => exact hFail6.val fun hOk =>
                vkHlr_v2_range_fail hdzI (B := 64) (S := 128) (by decide) rfl hc ⟨hOk.2.2.2.2.2.2.1,
                  hOk.2.2.2.2.2.2.2.1⟩
            · ftactic =>
                exact hFail6.val (fun hOk => by
                  have ⟨hx0, hy0, hz0⟩ := (vkHlr_v2_or3_eq_zero_iff hdxI hdyI hdzI).mp hc
                  rcases hOk.2.2.2.2.2.2.2.2 with h | h | h <;> omega)
            ftactic =>
              rename_i hrx hry hrz
              have hdx := vkHlr_v2_range_ok hdxI (B := 64) (S := 128) (by decide) rfl hrx
              have hdy := vkHlr_v2_range_ok hdyI (B := 64) (S := 128) (by decide) rfl hry
              have hdz := vkHlr_v2_range_ok hdzI (B := 64) (S := 128) (by decide) rfl hrz
              have hnz : d.x ≠ 0 ∨ d.y ≠ 0 ∨ d.z ≠ 0 := Classical.byContradiction fun h => by
                have hx0 : d.x = 0 := Classical.byContradiction fun hn => h (Or.inl hn)
                have hy0 : d.y = 0 := Classical.byContradiction fun hn => h (Or.inr (Or.inl hn))
                have hz0 : d.z = 0 := Classical.byContradiction fun hn => h (Or.inr (Or.inr hn))
                exact hc ((vkHlr_v2_or3_eq_zero_iff hdxI hdyI hdzI).mpr ⟨hx0, hy0, hz0⟩)
              have hOk : VkHlrCurvedSilhOk d s :=
                ⟨hSurfOk, hkNe0, hdx.1, hdx.2, hdy.1, hdy.2, hdz.1, hdz.2, hnz⟩
              let o := vkHlrComputeCurvedSilh d s
              obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13,
                hb14, hb15, hRhoGe, hRhoLt, hr12Ge, hr12Lt, hr22Ge, hr22Lt, hdw2Ge, hdw2Lt⟩ :=
                vkHlr_v2_curvedSilh_bounds hOk
              have hduBv : BitVec.ofInt 64 d.x * BitVec.ofInt 64 s.ux +
                  BitVec.ofInt 64 d.y * BitVec.ofInt 64 s.uy +
                  BitVec.ofInt 64 d.z * BitVec.ofInt 64 s.uz = BitVec.ofInt 64 o.du := by
                simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]; rfl
              have hdvBv : BitVec.ofInt 64 d.x * BitVec.ofInt 64 s.vx +
                  BitVec.ofInt 64 d.y * BitVec.ofInt 64 s.vy +
                  BitVec.ofInt 64 d.z * BitVec.ofInt 64 s.vz = BitVec.ofInt 64 o.dv := by
                simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]; rfl
              have hdwBv : BitVec.ofInt 64 d.x * BitVec.ofInt 64 s.wx +
                  BitVec.ofInt 64 d.y * BitVec.ofInt 64 s.wy +
                  BitVec.ofInt 64 d.z * BitVec.ofInt 64 s.wz = BitVec.ofInt 64 o.dw := by
                simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]; rfl
              have hgxBv : BitVec.ofInt 64 s.wy * BitVec.ofInt 64 d.z -
                  BitVec.ofInt 64 s.wz * BitVec.ofInt 64 d.y = BitVec.ofInt 64 o.gx := by
                simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_sub]; rfl
              have hgyBv : BitVec.ofInt 64 s.wz * BitVec.ofInt 64 d.x -
                  BitVec.ofInt 64 s.wx * BitVec.ofInt 64 d.z = BitVec.ofInt 64 o.gy := by
                simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_sub]; rfl
              have hgzBv : BitVec.ofInt 64 s.wx * BitVec.ofInt 64 d.y -
                  BitVec.ofInt 64 s.wy * BitVec.ofInt 64 d.x = BitVec.ofInt 64 o.gz := by
                simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_sub]; rfl
              have hRhoBv : BitVec.ofInt 64 o.du * BitVec.ofInt 64 o.du +
                  BitVec.ofInt 64 o.dv * BitVec.ofInt 64 o.dv = BitVec.ofNat 64 o.rhoDSq := by
                simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                apply BitVec.eq_of_toNat_eq
                rw [vkHlr_bv64_ofInt_toNat_of_nonneg hRhoGe hRhoLt, vkHlr_bv64_ofNat_toNat hb8]; rfl
              have hKindEq : ∀ n : Nat, n < 2 ^ 64 →
                  (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind) = BitVec.ofNat 64 n ↔ s.kind = n)
                    := fun n hn =>
                ⟨fun h => by
                  have := congrArg BitVec.toNat h; rw [hKindN,
                    vkHlr_bv64_ofNat_toNat hn] at this; exact this,
                 fun h => BitVec.eq_of_toNat_eq (by
                   rw [hKindN, vkHlr_bv64_ofNat_toNat hn]; exact h)⟩
              sym =>
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lux
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 luy
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 luz
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvx
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvy
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvz
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lwx
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lwy
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lwz
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lr1
                fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lr2
                fsteps_nogrp
                ftactic =>
                  rw [hduBv, hdvBv, hdwBv, hgxBv, hgyBv, hgzBv, hRhoBv]
                  let POut : Tup Val [i64, i64, i64, i64, i64, i64, i64] → Mem 64 → Prop :=
                    fun (sk, ng, ro, ri, px, py, pz, ()) m1 =>
                      m = m1 ∧ sk = BitVec.ofNat 64 o.silhKind ∧ ng = BitVec.ofNat 64 o.nGen ∧
                      ro = BitVec.ofInt 64 o.rOuter ∧ ri = BitVec.ofInt 64 o.rInner ∧
                      px = BitVec.ofInt 64 o.planeNx ∧ py = BitVec.ofInt 64 o.planeNy ∧
                      pz = BitVec.ofInt 64 o.planeNz
                  apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64, i64]) (P := POut)
                  · rintro _ ⟨sk, ng, ro, ri, px, py, pz, ⟨⟩⟩ _ ⟨rfl, hsk, hng, hro, hri, hpx, hpy,
                      hpz⟩
                    obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12,
                      ok13,
                      ok14, ok15, ⟨Q14, hm14⟩, hm16⟩ :=
                      vkHlr_store_curvedSilhOutSlot o hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10
                        hb11 hb12 hb13 hb14 hb15 hm
                    sym =>
                      fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hsk ok0
                      fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hng ok1
                      fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok2
                      fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok3
                      fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok4
                      fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok5
                      fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok6
                      fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok7
                      fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok8
                      fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hro ok9
                      fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hri ok10
                      fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hpx ok11
                      fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hpy ok12
                      fsteps_nogrp; ftactic => apply vkHlr_wp_store64_eq hpz ok13
                      fsteps_nogrp; ftactic =>
                        have lSc14 : loadVal _ i64 (sPtr +
                          8#64) = some (BitVec.ofNat 64 o.frameScale) :=
                          (vkHlr_surfRoAt_frame hm14 (fun mR h => (hRoR mR h).2)).2.2.2.1
                        apply vkHlr_wp_load64 lSc14
                      fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok14
                      fsteps_nogrp; ftactic => apply vkHlr_wp_store64 ok15
                      fsteps_nogrp; ftactic =>
                        exact hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => hOk, fun _ => rfl⟩
                          (fun _ => hm16) (fun h => absurd rfl h)
                  intro _ _
                  clear hm hRoR hQ hFail6 hSI lKind lSc lux luy luz lvx lvy lvz lwx lwy lwz lr1 lr2
                    ldx ldy ldz hdxI hdyI hdzI hdx hdy hdz hnz hSurfOk hOk
                    hduBv hdvBv hdwBv hgxBv hgyBv hgzBv hRhoBv
                  have hRhoZero : BitVec.ofNat 64 o.rhoDSq = 0 → o.rhoDSq = 0 := fun h => by
                    have := congrArg BitVec.toNat h; rwa [vkHlr_bv64_ofNat_toNat hb8] at this
                  have hRhoNz : ¬ BitVec.ofNat 64 o.rhoDSq = 0 → o.rhoDSq ≠ 0 := fun h h0 =>
                    h (by rw [h0]; rfl)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hk : s.kind = vkHlrSurfCylinder := (hKindEq 1 (by decide)).mp hc
                        apply wp_join_group (ts := [i64, i64, i64, i64, i64])
                          (P := fun (sk, ng, px, py, pz, ()) m1 =>
                            m = m1 ∧ sk = BitVec.ofNat 64 o.silhKind ∧ ng = BitVec.ofNat 64 o.nGen ∧
                            px = BitVec.ofInt 64 o.planeNx ∧ py = BitVec.ofInt 64 o.planeNy ∧
                            pz = BitVec.ofInt 64 o.planeNz)
                        · rintro _ ⟨sk, ng, px, py, pz, ⟨⟩⟩ _ ⟨rfl, hsk, hng, hpx, hpy, hpz⟩
                          sym => fsteps_nogrp; ftactic =>
                            refine ⟨rfl, hsk, hng, ?_, ?_, hpx, hpy, hpz⟩ <;>
                              (dsimp only [o,
                                vkHlrComputeCurvedSilh]; rw [ite_eq_left hk]; split <;> rfl)
                        intro _ _
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hnzR : o.rhoDSq ≠ 0 := hRhoNz hc
                              refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
                                (dsimp only [o, vkHlrComputeCurvedSilh] at hnzR ⊢
                                 rw [ite_eq_left hk, ite_eq_left hnzR]; try rfl)
                          ftactic =>
                            have hzR : o.rhoDSq = 0 := hRhoZero hc
                            refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
                              (dsimp only [o, vkHlrComputeCurvedSilh] at hzR ⊢
                               rw [ite_eq_left hk, ite_eq_right (by omega)]; try rfl)
                    ftactic =>
                      have hn1 : s.kind ≠ vkHlrSurfCylinder
                        := fun h => hc ((hKindEq 1 (by decide)).mpr h)
                      apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64, i64]) (P := POut)
                      · rintro _ ⟨sk, ng, ro, ri, px, py, pz, ⟨⟩⟩ _ h; sym => fsteps_nogrp
                      intro _ _
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hk2 : s.kind = vkHlrSurfCone := (hKindEq 2 (by decide)).mp hc
                            apply wp_call_of_spec; apply hCmp
                            dsimp only [vals, Arg.val, brepVkHlrCmpMulU64Spec]
                            have ha1 : (BitVec.ofInt 64 s.r1 *
                              BitVec.ofInt 64 s.r1).toNat = (s.r1 * s.r1).toNat := by
                              rw [vkHlr_bv64_ofInt_mul,
                                vkHlr_bv64_ofInt_toNat_of_nonneg hr12Ge hr12Lt]
                            have ha2 : (BitVec.ofInt 64 o.dw *
                              BitVec.ofInt 64 o.dw).toNat = (o.dw * o.dw).toNat := by
                              rw [vkHlr_bv64_ofInt_mul,
                                vkHlr_bv64_ofInt_toNat_of_nonneg hdw2Ge hdw2Lt]
                            have ha3 : (BitVec.ofInt 64 s.r2 *
                              BitVec.ofInt 64 s.r2).toNat = (s.r2 * s.r2).toNat := by
                              rw [vkHlr_bv64_ofInt_mul,
                                vkHlr_bv64_ofInt_toNat_of_nonneg hr22Ge hr22Lt]
                            have ha4 : (BitVec.ofNat 64 o.rhoDSq).toNat =
                              o.rhoDSq := vkHlr_bv64_ofNat_toNat hb8
                            rw [ha1, ha2, ha3, ha4]
                            have hLhsEq : ((s.r1 * s.r1).toNat : Int) * ((o.dw *
                              o.dw).toNat : Int) =
                                (s.r1 * s.r1) * (o.dw * o.dw) := by
                              rw [Int.toNat_of_nonneg hr12Ge, Int.toNat_of_nonneg hdw2Ge]
                            have hRhsEq : ((s.r2 * s.r2).toNat : Int) * (o.rhoDSq : Int) =
                                (s.r2 * s.r2) * (o.du * o.du + o.dv * o.dv) := by
                              rw [Int.toNat_of_nonneg hr22Ge]
                              have : (o.rhoDSq : Int) = o.du * o.du + o.dv * o.dv :=
                                Int.toNat_of_nonneg hRhoGe
                              rw [this]
                            apply wp_join_group (ts := [i64])
                              (P := fun (ng, ()) m1 => m = m1 ∧ ng = BitVec.ofNat 64 o.nGen)
                            · rintro _ ⟨ng, ⟨⟩⟩ _ ⟨rfl, hng⟩
                              sym =>
                                fsteps_nogrp; ftactic =>
                                  refine ⟨rfl, ?_, hng, ?_, ?_, ?_, ?_, ?_⟩ <;>
                                    (dsimp only [o, vkHlrComputeCurvedSilh]; rw [ite_eq_right hn1,
                                      ite_eq_left hk2]; try rfl)
                            intro _ hOuter
                            clear hKindEq ha1 ha2 ha3 ha4
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hltN : (s.r1 * s.r1).toNat * (o.dw * o.dw).toNat < (s.r2 *
                                    s.r2).toNat * o.rhoDSq := by
                                    unfold vkHlrCmpMulNat at hc; split at hc
                                    · assumption
                                    split at hc <;> exact absurd hc (by decide)
                                  have hltI : (s.r1 * s.r1) * (o.dw * o.dw) < (s.r2 * s.r2) *
                                    (o.du * o.du + o.dv * o.dv) := by
                                    rw [← hLhsEq, ← hRhsEq, ← Int.natCast_mul, ← Int.natCast_mul]
                                    exact Int.ofNat_lt.mpr hltN
                                  refine ⟨rfl, ?_⟩
                                  dsimp only [o, vkHlrComputeCurvedSilh] at hltI ⊢
                                  rw [ite_eq_right hn1, ite_eq_left hk2]; dsimp only
                                  rw [ite_eq_left hltI]; rfl
                              ftactic =>
                                have hne1 := hc
                                apply wp_join_group (ts := [i64])
                                  (P := fun (ng, ()) m1 => m = m1 ∧ ng = BitVec.ofNat 64 o.nGen)
                                · rintro _ ⟨ng, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                                  exact hOuter (BitVec.ofNat 64 o.nGen, ()) m ⟨rfl, rfl⟩
                                intro _ _
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      rename_i hEq0
                                      have heqN : (s.r1 * s.r1).toNat * (o.dw *
                                        o.dw).toNat = (s.r2 * s.r2).toNat * o.rhoDSq := by
                                        unfold vkHlrCmpMulNat at hEq0; split at hEq0
                                        · exact absurd hEq0 (by decide)
                                        split at hEq0
                                        · exact absurd hEq0 (by decide)
                                        omega
                                      have heqI : (s.r1 * s.r1) * (o.dw * o.dw) = (s.r2 * s.r2) *
                                        (o.du * o.du + o.dv * o.dv) := by
                                        rw [← hLhsEq, ← hRhsEq, ← Int.natCast_mul,
                                          ← Int.natCast_mul, heqN]
                                      have hnzR : o.rhoDSq ≠ 0 := hRhoNz hc
                                      refine ⟨rfl, ?_⟩
                                      dsimp only [o, vkHlrComputeCurvedSilh] at heqI hnzR ⊢
                                      rw [ite_eq_right hn1, ite_eq_left hk2]; dsimp only
                                      rw [ite_eq_right (by omega), ite_eq_left ⟨heqI, hnzR⟩]; rfl
                                  · ftactic =>
                                      have hzR : o.rhoDSq = 0 := hRhoZero hc
                                      have hnl : ¬ (s.r1 * s.r1) * (o.dw * o.dw) < (s.r2 * s.r2) *
                                        (o.du * o.du + o.dv * o.dv) := by
                                        have h0 : (0 : Int) ≤ (s.r1 * s.r1) * (o.dw *
                                          o.dw) := Int.mul_nonneg hr12Ge hdw2Ge
                                        rw [← hRhsEq, hzR]
                                        change ¬ s.r1 * s.r1 * (o.dw * o.dw) < _ * 0
                                        rw [Int.mul_zero]; omega
                                      refine ⟨rfl, ?_⟩
                                      dsimp only [o, vkHlrComputeCurvedSilh] at hzR hnl ⊢
                                      rw [ite_eq_right hn1, ite_eq_left hk2]; dsimp only
                                      rw [ite_eq_right hnl, ite_eq_right (by omega)]; rfl
                                  ftactic =>
                                    have hgtN : (s.r2 * s.r2).toNat * o.rhoDSq < (s.r1 *
                                      s.r1).toNat * (o.dw * o.dw).toNat := by
                                      unfold vkHlrCmpMulNat at hne1 hc
                                      by_cases h1 : (s.r1 * s.r1).toNat * (o.dw *
                                        o.dw).toNat < (s.r2 * s.r2).toNat * o.rhoDSq
                                      · rw [ite_eq_left h1] at hne1; exact absurd rfl hne1
                                      rw [ite_eq_right h1] at hc
                                      by_cases h2 : (s.r2 * s.r2).toNat * o.rhoDSq < (s.r1 *
                                        s.r1).toNat * (o.dw * o.dw).toNat
                                      · exact h2
                                      rw [ite_eq_right h2] at hc; exact absurd rfl hc
                                    have hgtI : (s.r2 * s.r2) * (o.du * o.du +
                                      o.dv * o.dv) < (s.r1 * s.r1) * (o.dw * o.dw) := by
                                      rw [← hLhsEq, ← hRhsEq, ← Int.natCast_mul, ← Int.natCast_mul]
                                      exact Int.ofNat_lt.mpr hgtN
                                    refine ⟨rfl, ?_⟩
                                    dsimp only [o, vkHlrComputeCurvedSilh] at hgtI ⊢
                                    rw [ite_eq_right hn1, ite_eq_left hk2]; dsimp only
                                    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
                        ftactic =>
                          have hn2 : s.kind ≠ vkHlrSurfCone
                            := fun h => hc ((hKindEq 2 (by decide)).mpr h)
                          apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64,
                            i64]) (P := POut)
                          · rintro _ ⟨sk, ng, ro, ri, px, py, pz, ⟨⟩⟩ _ h; sym => fsteps_nogrp
                          intro _ _
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hk3 : s.kind = vkHlrSurfSphere := (hKindEq 3 (by decide)).mp hc
                                refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                                  (dsimp only [o, vkHlrComputeCurvedSilh]; rw [ite_eq_right hn1,
                                    ite_eq_right hn2, ite_eq_left hk3]; try rfl)
                            ftactic =>
                              have hn3 : s.kind ≠ vkHlrSurfSphere
                                := fun h => hc ((hKindEq 3 (by decide)).mpr h)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_join_group (ts := [i64, i64, i64, i64])
                                    (P := fun (sk, px, py, pz, ()) m1 =>
                                      m = m1 ∧ sk = BitVec.ofNat 64 o.silhKind ∧
                                      px = BitVec.ofInt 64 o.planeNx ∧
                                        py = BitVec.ofInt 64 o.planeNy ∧
                                      pz = BitVec.ofInt 64 o.planeNz)
                                  · rintro _ ⟨sk, px, py, pz, ⟨⟩⟩ _ ⟨rfl, hsk, hpx, hpy, hpz⟩
                                    sym => fsteps_nogrp; ftactic =>
                                      refine ⟨rfl, hsk, ?_, ?_, ?_, hpx, hpy, hpz⟩ <;>
                                        (dsimp only [o, vkHlrComputeCurvedSilh]
                                         rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3]
                                         split <;> simp only [vkHlr_bv64_ofInt_add,
                                           vkHlr_bv64_ofInt_sub] <;> try rfl)
                                  intro _ _
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hzR : o.rhoDSq = 0 := hRhoZero hc
                                        refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
                                          (dsimp only [o, vkHlrComputeCurvedSilh] at hzR ⊢
                                           rw [ite_eq_right hn1, ite_eq_right hn2,
                                             ite_eq_right hn3, ite_eq_left hzR]; try rfl)
                                    ftactic =>
                                      have hnzR : o.rhoDSq ≠ 0 := hRhoNz hc
                                      refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
                                        (dsimp only [o, vkHlrComputeCurvedSilh] at hnzR ⊢
                                         rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3,
                                           ite_eq_right hnzR]; try rfl)

#assert_std3 brep_vkhlr_curved_silhouette_wp

end LeanQbe.T.Examples.BRep.Proofs
