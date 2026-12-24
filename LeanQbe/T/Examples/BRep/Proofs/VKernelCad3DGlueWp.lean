/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreWp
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
# FrameCalc V2.10 Gap-4a Host-Glue WP Proofs (`17`–`19`, 100% Tier-1)
  (`BRep/Proofs/VKernelCad3DGlueWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 400` lines, `<= 100` cols):
17. `vkCad3d_pt_in_convex_prim_wp`
18. `vkCad3d_check_convex_containment_wp`
19. `vkCad3d_pbt_push_i64_wp`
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

/-! ## 1. Arithmetic & Memory Helpers for Functions `17`–`19` -/

private theorem gl_bv64_neg_abs {x : Int} (hx : vkCad3dInI64 x) (hNeg : x < 0) :
    (0#64 - BitVec.ofInt 64 x).toNat = x.natAbs := by
  have hPos : 0 < -x := by omega
  have hLe : -x < 2 ^ 64 := by unfold vkCad3dInI64 at hx; omega
  rw [show (0#64 : BitVec 64) = 0 from rfl, vkCad3d_bv64_neg_ofInt, BitVec.toNat_ofInt]
  have hMod : (-x) % ((2 ^ 64 : Nat) : Int) = -x := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hMod]; omega

private theorem gl_bv64_nonneg_abs {x : Int} (hx : vkCad3dInI64 x) (hGe : 0 ≤ x) :
    (BitVec.ofInt 64 x).toNat = x.natAbs := by
  have hLe : x < 2 ^ 64 := by unfold vkCad3dInI64 at hx; omega
  rw [BitVec.toNat_ofInt]
  have hMod : x % ((2 ^ 64 : Nat) : Int) = x := Int.emod_eq_of_lt hGe (by omega)
  rw [hMod]; omega

private theorem gl_u128_sum_sq_lt_bound {ax ay ar : BitVec 64}
    (hArB : ar.toNat < 2 ^ 63) (hAx : ax.toNat < ar.toNat) (hAy : ay.toNat < ar.toNat) :
    let p1Lo := ax * ax; let p1Hi := BitVec.ofNat 64 (vkCad3dUmul64Hi ax.toNat ax.toNat)
    let p2Lo := ay * ay; let p2Hi := BitVec.ofNat 64 (vkCad3dUmul64Hi ay.toNat ay.toNat)
    let slo := p1Lo + p2Lo
    let cry : Nat := if slo.toNat < p1Lo.toNat then 1 else 0
    let shi := p1Hi + p2Hi + BitVec.ofNat 64 cry
    let rlo := ar * ar; let rhi := BitVec.ofNat 64 (vkCad3dUmul64Hi ar.toNat ar.toNat)
    ((shi.toNat < rhi.toNat ∨ (shi = rhi ∧ slo.toNat < rlo.toNat)) ↔
      ax.toNat * ax.toNat + ay.toNat * ay.toNat < ar.toNat * ar.toNat) := by
  intro p1Lo p1Hi p2Lo p2Hi slo cry shi rlo rhi
  have hMod : ∀ u : BitVec 64,
      (u * u).toNat + 2 ^ 64 * vkCad3dUmul64Hi u.toNat u.toNat = u.toNat * u.toNat := fun u => by
    unfold vkCad3dUmul64Hi
    rw [BitVec.toNat_mul, Nat.add_comm, Nat.div_add_mod]
  have hHiLt : ∀ u : BitVec 64, u.toNat < 2 ^ 63 →
      vkCad3dUmul64Hi u.toNat u.toNat < 2 ^ 62 := fun u hu => by
    unfold vkCad3dUmul64Hi
    have : u.toNat * u.toNat < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul'' hu hu; omega
  have hP1 := hMod ax; have hP2 := hMod ay; have hR := hMod ar
  have hP1H : p1Hi.toNat = vkCad3dUmul64Hi ax.toNat ax.toNat :=
    vkCad3d_bv64_ofNat_toNat (Nat.lt_trans (hHiLt ax (by omega)) (by decide))
  have hP2H : p2Hi.toNat = vkCad3dUmul64Hi ay.toNat ay.toNat :=
    vkCad3d_bv64_ofNat_toNat (Nat.lt_trans (hHiLt ay (by omega)) (by decide))
  have hRH : rhi.toNat = vkCad3dUmul64Hi ar.toNat ar.toNat :=
    vkCad3d_bv64_ofNat_toNat (Nat.lt_trans (hHiLt ar hArB) (by decide))
  have hCr : cry ≤ 1 := by dsimp only [cry]; split <;> omega
  have hSloEq : slo.toNat + 2 ^ 64 * cry = p1Lo.toNat + p2Lo.toNat := by
    dsimp only [slo, cry]; rw [BitVec.toNat_add]
    have h1 := p1Lo.isLt; have h2 := p2Lo.isLt
    by_cases hC : p1Lo.toNat + p2Lo.toNat < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hC]
      simp only [show ¬ (p1Lo.toNat + p2Lo.toNat < p1Lo.toNat) by omega, ↓reduceIte]; omega
    · have hM : (p1Lo.toNat + p2Lo.toNat) % 2 ^ 64 = p1Lo.toNat + p2Lo.toNat - 2 ^ 64 := by omega
      rw [hM]
      simp only [show p1Lo.toNat + p2Lo.toNat - 2 ^ 64 < p1Lo.toNat by omega, ↓reduceIte]; omega
  have hP1Lt : p1Hi.toNat < 2 ^ 62 := by rw [hP1H]; exact hHiLt ax (by omega)
  have hP2Lt : p2Hi.toNat < 2 ^ 62 := by rw [hP2H]; exact hHiLt ay (by omega)
  have hShiN : shi.toNat = p1Hi.toNat + p2Hi.toNat + cry := by
    have hP12 : p1Hi.toNat + p2Hi.toNat < 2 ^ 64 := by omega
    have hP12c : (p1Hi.toNat + p2Hi.toNat) % 2 ^ 64 + cry < 2 ^ 64 := by
      rw [Nat.mod_eq_of_lt hP12]; omega
    have hCryN : (BitVec.ofNat 64 cry).toNat = cry := vkCad3d_bv64_ofNat_toNat (by omega)
    dsimp only [shi]
    rw [BitVec.toNat_add, BitVec.toNat_add, hCryN, Nat.mod_eq_of_lt hP12c, Nat.mod_eq_of_lt hP12]
  have hTotL : slo.toNat + 2 ^ 64 * shi.toNat = ax.toNat * ax.toNat + ay.toNat * ay.toNat := by
    dsimp only [p1Lo, p2Lo] at hSloEq
    rw [hShiN, hP1H, hP2H]; omega
  have hTotR : rlo.toNat + 2 ^ 64 * rhi.toNat = ar.toNat * ar.toNat := by
    rw [hRH]; exact hR
  have hSloLt := slo.isLt; have hRloLt := rlo.isLt
  constructor
  · rintro (hLt | ⟨hEq, hLo⟩)
    · omega
    · rw [hEq] at hTotL; omega
  · intro hLt
    by_cases hH : shi.toNat < rhi.toNat
    · exact Or.inl hH
    · by_cases hE : shi.toNat = rhi.toNat
      · exact Or.inr ⟨BitVec.eq_of_toNat_eq hE, by omega⟩
      · omega

private theorem gl_int_sq_eq_natAbs (x : Int) : x * x = ((x.natAbs * x.natAbs : Nat) : Int) := by
  have : ((x.natAbs : Int) * (x.natAbs : Int)) = x * x := by
    cases Int.natAbs_eq x with
    | inl h => rw [← h]
    | inr h =>
        have h' : (x.natAbs : Int) = -x := by omega
        rw [h', Int.neg_mul_neg]
  exact_mod_cast this.symm

private theorem gl_cyl_bounds {a : VkCad3dPrimDescModel} {px py pz margin : Int} {scPt : Nat}
    (ha : vkCad3dPrimValidA a) (hCyl : a.kind = vkCad3dPrimCylinder)
    (hSc1 : 1 ≤ scPt) (hScM : scPt ≤ vkabFrameScaleMax)
    (hM0 : 0 ≤ margin) (hMM : margin ≤ vkCad3dCoordBound)
    (hPx : -(32768 * (scPt : Int)) ≤ px ∧ px ≤ 32768 * (scPt : Int))
    (hPy : -(32768 * (scPt : Int)) ≤ py ∧ py ≤ 32768 * (scPt : Int))
    (hPz : -(32768 * (scPt : Int)) ≤ pz ∧ pz ≤ 32768 * (scPt : Int)) :
    let sp : Int := (scPt : Int)
    let sa : Int := (a.frameScale : Int)
    let spsa := sp * sa
    let dx := px - sp * a.cx; let dy := py - sp * a.cy; let dz := pz - sp * a.cz
    let lx := dx * a.ux + dy * a.uy + dz * a.uz
    let ly := dx * a.vx + dy * a.vy + dz * a.vz
    let lz := dx * a.wx + dy * a.wy + dz * a.wz
    vkCad3dInI64 dx ∧ vkCad3dInI64 dy ∧ vkCad3dInI64 dz ∧
    vkCad3dInI64 lx ∧ vkCad3dInI64 ly ∧ vkCad3dInI64 lz ∧
    vkCad3dInI64 (spsa * (a.z0 + margin)) ∧ vkCad3dInI64 (spsa * (a.z1 - margin)) ∧
    vkCad3dInI64 (spsa * (a.r1 - margin)) ∧
    (margin < a.r1 → 0 < spsa * (a.r1 - margin) ∧ spsa * (a.r1 - margin) < 2 ^ 63) := by
  have hCb := ha.1; unfold vkCad3dPrimCoordsBounded vkCad3dInCoord vkCad3dCoordBound at hCb
  have hOr : vkCad3dPrimFrameOrtho a := by
    rcases ha.2 with h | h | h
    · rw [hCyl] at h; exact absurd h.1 (by decide)
    · rw [hCyl] at h; exact absurd h.1 (by decide)
    · exact h.2.2.2
  unfold vkCad3dPrimFrameOrtho vkabInFrame at hOr
  unfold vkabFrameScaleMax at hCb hScM
  unfold vkCad3dCoordBound at hMM
  have hdxB : -50331648 ≤ px - (scPt : Int) * a.cx ∧ px - (scPt : Int) * a.cx ≤ 50331648 := by
    have := vkCad3d_surf_prod_bound (A := 1024) (B := 16384) (a := (scPt : Int)) (b := a.cx)
      (by omega) ⟨by omega, by omega⟩; omega
  have hdyB : -50331648 ≤ py - (scPt : Int) * a.cy ∧ py - (scPt : Int) * a.cy ≤ 50331648 := by
    have := vkCad3d_surf_prod_bound (A := 1024) (B := 16384) (a := (scPt : Int)) (b := a.cy)
      (by omega) ⟨by omega, by omega⟩; omega
  have hdzB : -50331648 ≤ pz - (scPt : Int) * a.cz ∧ pz - (scPt : Int) * a.cz ≤ 50331648 := by
    have := vkCad3d_surf_prod_bound (A := 1024) (B := 16384) (a := (scPt : Int)) (b := a.cz)
      (by omega) ⟨by omega, by omega⟩; omega
  have hSpsa : 1 ≤ (scPt : Int) * (a.frameScale : Int) ∧
      (scPt : Int) * (a.frameScale : Int) ≤ 1048576 := by
    have := vkCad3d_surf_prod_bound (A := 1024) (B := 1024)
      (a := (scPt : Int)) (b := (a.frameScale : Int)) (by omega) (by omega)
    have hPos : 0 < (scPt : Int) * (a.frameScale : Int) := Int.mul_pos (by omega) (by omega)
    omega
  have hProd : ∀ d f : Int, -50331648 ≤ d ∧ d ≤ 50331648 → -1024 ≤ f ∧ f ≤ 1024 →
      -51539607552 ≤ d * f ∧ d * f ≤ 51539607552 := fun d f hd hf =>
    vkCad3d_surf_prod_bound (A := 50331648) (B := 1024) hd hf
  have hMul : ∀ t : Int, -32768 ≤ t ∧ t ≤ 32768 →
      -34359738368 ≤ (scPt : Int) * (a.frameScale : Int) * t ∧
      (scPt : Int) * (a.frameScale : Int) * t ≤ 34359738368 := fun t ht =>
    vkCad3d_surf_prod_bound (A := 1048576) (B := 32768) (by omega) ht
  have := hProd _ _ hdxB hOr.1; have := hProd _ _ hdyB hOr.2.1; have := hProd _ _ hdzB hOr.2.2.1
  have := hProd _ _ hdxB hOr.2.2.2.1; have := hProd _ _ hdyB hOr.2.2.2.2.1
  have := hProd _ _ hdzB hOr.2.2.2.2.2.1
  have := hProd _ _ hdxB hOr.2.2.2.2.2.2.1; have := hProd _ _ hdyB hOr.2.2.2.2.2.2.2.1
  have := hProd _ _ hdzB hOr.2.2.2.2.2.2.2.2.1
  have hM0' := hMul (a.z0 + margin) (by omega)
  have hM1' := hMul (a.z1 - margin) (by omega)
  have hMr' := hMul (a.r1 - margin) (by omega)
  unfold vkCad3dInI64
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, fun hLt => ⟨Int.mul_pos (by omega) (by omega), by omega⟩⟩

private theorem gl_sph_bounds {a : VkCad3dPrimDescModel} {px py pz margin : Int} {scPt : Nat}
    (ha : vkCad3dPrimValidA a) (hSc1 : 1 ≤ scPt) (hScM : scPt ≤ vkabFrameScaleMax)
    (hM0 : 0 ≤ margin) (hMM : margin ≤ vkCad3dCoordBound)
    (hPx : -(32768 * (scPt : Int)) ≤ px ∧ px ≤ 32768 * (scPt : Int))
    (hPy : -(32768 * (scPt : Int)) ≤ py ∧ py ≤ 32768 * (scPt : Int))
    (hPz : -(32768 * (scPt : Int)) ≤ pz ∧ pz ≤ 32768 * (scPt : Int)) :
    let sp : Int := (scPt : Int)
    let dx := px - sp * a.cx; let dy := py - sp * a.cy; let dz := pz - sp * a.cz
    let lim := sp * (a.r1 - margin)
    vkCad3dInI64 (dx * dx + dy * dy + dz * dz) ∧ vkCad3dInI64 (lim * lim) := by
  have hCb := ha.1; unfold vkCad3dPrimCoordsBounded vkCad3dInCoord vkCad3dCoordBound at hCb
  unfold vkabFrameScaleMax at hScM; unfold vkCad3dCoordBound at hMM
  have hdxB : -50331648 ≤ px - (scPt : Int) * a.cx ∧ px - (scPt : Int) * a.cx ≤ 50331648 := by
    have := vkCad3d_surf_prod_bound (A := 1024) (B := 16384) (a := (scPt : Int)) (b := a.cx)
      (by omega) ⟨by omega, by omega⟩; omega
  have hdyB : -50331648 ≤ py - (scPt : Int) * a.cy ∧ py - (scPt : Int) * a.cy ≤ 50331648 := by
    have := vkCad3d_surf_prod_bound (A := 1024) (B := 16384) (a := (scPt : Int)) (b := a.cy)
      (by omega) ⟨by omega, by omega⟩; omega
  have hdzB : -50331648 ≤ pz - (scPt : Int) * a.cz ∧ pz - (scPt : Int) * a.cz ≤ 50331648 := by
    have := vkCad3d_surf_prod_bound (A := 1024) (B := 16384) (a := (scPt : Int)) (b := a.cz)
      (by omega) ⟨by omega, by omega⟩; omega
  have hLim : -33554432 ≤ (scPt : Int) * (a.r1 - margin) ∧
      (scPt : Int) * (a.r1 - margin) ≤ 33554432 :=
    vkCad3d_surf_prod_bound (A := 1024) (B := 32768) (by omega) (by omega)
  have := vkCad3d_surf_prod_bound (A := 50331648) (B := 50331648) hdxB hdxB
  have := vkCad3d_surf_prod_bound (A := 50331648) (B := 50331648) hdyB hdyB
  have := vkCad3d_surf_prod_bound (A := 50331648) (B := 50331648) hdzB hdzB
  have := vkCad3d_surf_prod_bound (A := 33554432) (B := 33554432) hLim hLim
  unfold vkCad3dInI64; exact ⟨by omega, by omega⟩

private theorem gl_pbtNum_store {p : BitVec 64} (n : VkCad3dPbtNumModel)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hRg : n.off < 2 ^ 64 ∧ n.len < 2 ^ 64 ∧ n.neg < 2 ^ 64 ∧ n.pad < 2 ^ 64)
    (hm : (VkCad3dWord64Slots p 4 ⋆ R) m) :
    let m0 := storeMem m  i64 p           (BitVec.ofNat 64 n.off)
    let m1 := storeMem m0 i64 (p + 8#64)  (BitVec.ofNat 64 n.len)
    let m2 := storeMem m1 i64 (p + 16#64) (BitVec.ofNat 64 n.neg)
    let m3 := storeMem m2 i64 (p + 24#64) (BitVec.ofNat 64 n.pad)
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧ storeOk m1 i64 (p + 16#64) ∧
    storeOk m2 i64 (p + 24#64) ∧ (VkCad3dPbtNumAt p n ⋆ R) m3 := by
  have hW4 : VkCad3dWord64Slots p 4 =
      ((fun mx => ∃ w : BitVec 64, cell64 p w mx) ⋆
       (fun mx => ∃ w : BitVec 64, cell64 (p + 8#64) w mx) ⋆
       (fun mx => ∃ w : BitVec 64, cell64 (p + 16#64) w mx) ⋆
       (fun mx => ∃ w : BitVec 64, cell64 (p + 24#64) w mx)) := by
    simp only [VkCad3dWord64Slots]
    rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hW4] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨_, h0⟩, hR0⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  obtain ⟨s0, hm0⟩ := store_cell64 (BitVec.ofNat 64 n.off) (sep_iff.mpr ⟨m1, m2, hu, hdj, h0, hR0⟩)
  obtain ⟨m1, m2, hu, hdj, ⟨_, h1⟩, hR1⟩ := sep_iff.mp (fperm% hm0 :
    ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) _)
  obtain ⟨s1, hm1⟩ := store_cell64 (BitVec.ofNat 64 n.len) (sep_iff.mpr ⟨m1, m2, hu, hdj, h1, hR1⟩)
  obtain ⟨m1, m2, hu, hdj, ⟨_, h2⟩, hR2⟩ := sep_iff.mp (fperm% hm1 :
    ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ _) _)
  obtain ⟨s2, hm2⟩ := store_cell64 (BitVec.ofNat 64 n.neg) (sep_iff.mpr ⟨m1, m2, hu, hdj, h2, hR2⟩)
  obtain ⟨m1, m2, hu, hdj, ⟨_, h3⟩, hR3⟩ := sep_iff.mp (fperm% hm2 :
    ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ _) _)
  obtain ⟨s3, hm3⟩ := store_cell64 (BitVec.ofNat 64 n.pad) (sep_iff.mpr ⟨m1, m2, hu, hdj, h3, hR3⟩)
  refine ⟨s0, s1, s2, s3, ?_⟩
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% hm3 :
    ((cell64 p _ ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆ cell64 (p + 24#64) _) ⋆ R) _)
  exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2, hCa⟩, hRb⟩

private theorem gl_word64_arr_snoc {p : BitVec 64} {xs : List Nat} {x : Nat} :
    VkCad3dWord64ArrayAt p (xs ++ [x]) =
      (VkCad3dWord64ArrayAt p xs ⋆
       (fun m => x < 2 ^ 64 ∧ cell64 (p + BitVec.ofNat 64 (8 * xs.length))
         (BitVec.ofNat 64 x) m)) :=
  vkCad3d_gen_arr_snoc (A := fun q v => fun m => v < 2 ^ 64 ∧ cell64 q (BitVec.ofNat 64 v) m)
    (F := VkCad3dWord64ArrayAt) (s := 8) (fun _ => rfl) (fun _ _ _ => rfl) xs x

private theorem gl_word64_slots_uncons {base : BitVec 64} {n cap : Nat} (hLt : n < cap) :
    VkCad3dWord64Slots (base + BitVec.ofNat 64 (8 * n)) (cap - n) =
      ((fun m => ∃ w : BitVec 64, cell64 (base + BitVec.ofNat 64 (8 * n)) w m) ⋆
       VkCad3dWord64Slots (base + BitVec.ofNat 64 (8 * (n + 1))) (cap - (n + 1))) :=
  vkCad3d_gen_slots_uncons (base := base) (s := 8)
    (Sl := fun q m => ∃ w : BitVec 64, cell64 q w m) (S := VkCad3dWord64Slots)
    (fun _ _ => rfl) hLt

private theorem gl_pbt_mag_lo_hi (v : BitVec 64) (_hv0 : v ≠ 0#64) :
    let mag : BitVec 64 := if v.toInt < 0 then 0#64 - v else v
    mag.toNat = v.toInt.natAbs ∧
    (mag &&& BitVec.ofNat 64 0xFFFFFFFF).toNat = v.toInt.natAbs % 2 ^ 32 ∧
    (mag >>> (32 : Nat)).toNat = v.toInt.natAbs / 2 ^ 32 := by
  have hMag : (if v.toInt < 0 then 0#64 - v else v).toNat = v.toInt.natAbs := by
    have hvI : vkCad3dInI64 v.toInt := by
      have := v.le_toInt; have := v.toInt_lt; unfold vkCad3dInI64; omega
    by_cases hN : v.toInt < 0
    · simp only [hN, ↓reduceIte]
      have h1 := gl_bv64_neg_abs hvI hN; rwa [@BitVec.ofInt_toInt 64 v] at h1
    · simp only [hN, ↓reduceIte]
      have h1 := gl_bv64_nonneg_abs hvI (by omega); rwa [@BitVec.ofInt_toInt 64 v] at h1
  refine ⟨hMag, ?_, ?_⟩
  · rw [BitVec.toNat_and, hMag,
      show (BitVec.ofNat 64 0xFFFFFFFF).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  · rw [BitVec.toNat_ushiftRight, hMag, Nat.shiftRight_eq_div_pow]

/-! ## 2. Function `17`: `vkCad3d_pt_in_convex_prim_wp` -/

/-- 17. `brep_vkcad3d_pt_in_convex_prim`: exact zero-`sqrt` point-in-convex-primitive check. -/
public theorem vkCad3d_pt_in_convex_prim_wp (Γ : Env)
    (hUmul : Γ.Has "brep_vkcad3d_umul64_hi" vkCad3dUmul64HiSpec) :
    ∀ xs m Q X, vkCad3dPtInConvexPrimSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_pt_in_convex_prim.body xs m Q X := by
  dsimp [brep_vkcad3d_pt_in_convex_prim, vkCad3dPtInConvexPrimSpec]
  rintro ⟨aPtr, px, py, pz, margin, scBv, ⟨⟩⟩ m Q X ⟨a, hA, haVal, hPtB, hQ⟩
  dsimp only at hA hPtB hQ
  have hHold : VkCad3dHold (Q ((if vkCad3dPtInConvexPrimBool a px.toInt py.toInt pz.toInt
      margin.toInt scBv.toNat then 1#64 else 0#64), ()) m) := ⟨hQ⟩
  clear hQ
  have hR1 : vkCad3dPtInConvexPrimBool a px.toInt py.toInt pz.toInt margin.toInt scBv.toNat = true →
      Q (1#64, ()) m := fun h => by have := hHold.val; simp only [h, ↓reduceIte] at this; exact this
  have hR0 : vkCad3dPtInConvexPrimBool a px.toInt py.toInt pz.toInt
      margin.toInt scBv.toNat = false →
      Q (0#64, ()) m := fun h => by
    have := hHold.val; simp only [h, Bool.false_eq_true, ↓reduceIte] at this; exact this
  rcases hA with ⟨hk64, hsc64, hcxR, hcyR, hczR, huxR, huyR, huzR, hvxR, hvyR, hvzR,
    hwxR, hwyR, hwzR, hr1R, _, hz0R, hz1R, hbmxR, hbmyR, hbmzR, hbMxR, hbMyR, hbMzR,
    lk, lsc, lcx, lcy, lcz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1, _, lz0, lz1,
    lbmx, lbmy, lbmz, lbMx, lbMy, lbMz⟩
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have h1024 : (1024 : BitVec 64).toNat = 1024 := rfl
  have h0R : vkCad3dInI64 0 := ⟨by decide, by decide⟩
  have h16kR : vkCad3dInI64 16384 := ⟨by decide, by decide⟩
  have hMargR : vkCad3dInI64 margin.toInt := by
    have := margin.le_toInt; have := margin.toInt_lt; unfold vkCad3dInI64; omega
  have hPxR : vkCad3dInI64 px.toInt := by
    have := px.le_toInt; have := px.toInt_lt; unfold vkCad3dInI64; omega
  have hPyR : vkCad3dInI64 py.toInt := by
    have := py.le_toInt; have := py.toInt_lt; unfold vkCad3dInI64; omega
  have hPzR : vkCad3dInI64 pz.toInt := by
    have := pz.le_toInt; have := pz.toInt_lt; unfold vkCad3dInI64; omega
  have hkN := vkCad3d_bv64_ofNat_toNat hk64
  have hscN := vkCad3d_bv64_ofNat_toNat hsc64
  have hBadPre : (scBv.toNat = 0 ∨ scBv.toNat > vkabFrameScaleMax ∨
      margin.toInt < 0 ∨ margin.toInt > vkCad3dCoordBound) →
      vkCad3dPtInConvexPrimBool a px.toInt py.toInt pz.toInt margin.toInt scBv.toNat = false :=
    fun h => by
      unfold vkabFrameScaleMax vkCad3dCoordBound at h
      unfold vkCad3dPtInConvexPrimBool vkabFrameScaleMax vkCad3dCoordBound
      have hT : (scBv.toNat == 0 || decide (1024 < scBv.toNat) ||
          decide (margin.toInt < 0) || decide (16384 < margin.toInt)) = true := by
        rcases h with h | h | h | h <;> simp [h] <;> omega
      simp only [hT, ↓reduceIte]
  have hMargEq : BitVec.ofInt 64 margin.toInt = margin := @BitVec.ofInt_toInt 64 margin
  have hPxEq : BitVec.ofInt 64 px.toInt = px := @BitVec.ofInt_toInt 64 px
  have hPyEq : BitVec.ofInt 64 py.toInt = py := @BitVec.ofInt_toInt 64 py
  have hPzEq : BitVec.ofInt 64 pz.toInt = pz := @BitVec.ofInt_toInt 64 pz
  unfold Func.wp brep_vkcad3d_pt_in_convex_prim_body
  c0_hfast_nogrp
  · exact hR0 (hBadPre (Or.inl (by rw [hc]; rfl)))
  · exact hR0 (hBadPre (Or.inr (Or.inl (by unfold vkabFrameScaleMax; omega))))
  · rw [← hMargEq] at hc
    exact hR0 (hBadPre (Or.inr (Or.inr (Or.inl ((vkCad3d_bv64_slt_iff hMargR h0R).mp hc)))))
  · rw [← hMargEq] at hc
    exact hR0 (hBadPre (Or.inr (Or.inr (Or.inr (by
      unfold vkCad3dCoordBound; exact (vkCad3d_bv64_slt_iff h16kR hMargR).mp hc)))))
  rename_i hScNe0 hScLe hMGe0
  have hSc1 : 1 ≤ scBv.toNat := by
    have hne : scBv.toNat ≠ 0 := fun h0 => hScNe0 (BitVec.eq_of_toNat_eq (by omega)); omega
  have hScM : scBv.toNat ≤ vkabFrameScaleMax := by unfold vkabFrameScaleMax; omega
  have hM0 : 0 ≤ margin.toInt := by
    rw [← hMargEq] at hMGe0
    have := vkCad3d_bv64_slt_false hMargR h0R hMGe0; omega
  have hMM : margin.toInt ≤ vkCad3dCoordBound := by
    rw [← hMargEq] at hc
    have := vkCad3d_bv64_slt_false h16kR hMargR hc; unfold vkCad3dCoordBound; omega
  have hPtB' := hPtB hSc1 hScM
  have hPreFalse : (scBv.toNat == 0 || decide (vkabFrameScaleMax < scBv.toNat) ||
      decide (margin.toInt < 0) || decide (vkCad3dCoordBound < margin.toInt)) = false := by
    unfold vkabFrameScaleMax vkCad3dCoordBound at *; simp; omega
  have hScBv : scBv = BitVec.ofInt 64 (scBv.toNat : Int) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]
    have hLt : ((scBv.toNat : Int)) < (2 ^ 64 : Nat) := by
      unfold vkabFrameScaleMax at hScM; omega
    rw [Int.emod_eq_of_lt (by omega) hLt]; simp
  have hScI : vkCad3dInI64 (scBv.toNat : Int) := by
    unfold vkabFrameScaleMax at hScM; unfold vkCad3dInI64; omega
  have hCb := haVal.1; unfold vkCad3dPrimCoordsBounded vkCad3dInCoord vkCad3dCoordBound at hCb
  apply vkCad3d_wp_load64 lk; c0_hfast_nogrp
  · -- Case `BOX` (`kind = 0`)
    have hk0 : a.kind = vkCad3dPrimBox := by
      have := congrArg BitVec.toNat hc; rw [hkN, h0N] at this; exact this
    have hSpMul : ∀ v : Int, -32768 ≤ v ∧ v ≤ 32768 →
        vkCad3dInI64 ((scBv.toNat : Int) * v) := fun v hv => by
      have := vkCad3d_surf_prod_bound (A := 1024) (B := 32768)
        (a := (scBv.toNat : Int)) (b := v) (by unfold vkabFrameScaleMax at hScM; omega) hv
      unfold vkCad3dInI64; omega
    have hB0 := hSpMul (a.bminX + margin.toInt) (by unfold vkCad3dCoordBound at hMM; omega)
    have hB1 := hSpMul (a.bmaxX - margin.toInt) (by unfold vkCad3dCoordBound at hMM; omega)
    have hB2 := hSpMul (a.bminY + margin.toInt) (by unfold vkCad3dCoordBound at hMM; omega)
    have hB3 := hSpMul (a.bmaxY - margin.toInt) (by unfold vkCad3dCoordBound at hMM; omega)
    have hB4 := hSpMul (a.bminZ + margin.toInt) (by unfold vkCad3dCoordBound at hMM; omega)
    have hB5 := hSpMul (a.bmaxZ - margin.toInt) (by unfold vkCad3dCoordBound at hMM; omega)
    have hBoxF : ∀ (hFail : ¬ ((scBv.toNat : Int) * (a.bminX + margin.toInt) < px.toInt ∧
        px.toInt < (scBv.toNat : Int) * (a.bmaxX - margin.toInt) ∧
        (scBv.toNat : Int) * (a.bminY + margin.toInt) < py.toInt ∧
        py.toInt < (scBv.toNat : Int) * (a.bmaxY - margin.toInt) ∧
        (scBv.toNat : Int) * (a.bminZ + margin.toInt) < pz.toInt ∧
        pz.toInt < (scBv.toNat : Int) * (a.bmaxZ - margin.toInt))),
        Q (0#64, ()) m := fun hFail => hR0 (by
      unfold vkCad3dPtInConvexPrimBool; simp only [hPreFalse, hk0, beq_self_eq_true, ↓reduceIte]
      exact decide_eq_false hFail)
    apply vkCad3d_wp_load64 lbmx; c0_hfast_nogrp
    · rw [hScBv, ← hMargEq, ← hPxEq, vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_mul] at hc
      have := (vkCad3d_bv64_sle_iff hPxR hB0).mp hc; exact hBoxF (by omega)
    apply vkCad3d_wp_load64 lbMx; c0_hfast_nogrp
    · rw [hScBv, ← hMargEq, ← hPxEq, vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul] at hc
      have := (vkCad3d_bv64_sle_iff hB1 hPxR).mp hc; exact hBoxF (by omega)
    apply vkCad3d_wp_load64 lbmy; c0_hfast_nogrp
    · rw [hScBv, ← hMargEq, ← hPyEq, vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_mul] at hc
      have := (vkCad3d_bv64_sle_iff hPyR hB2).mp hc; exact hBoxF (by omega)
    apply vkCad3d_wp_load64 lbMy; c0_hfast_nogrp
    · rw [hScBv, ← hMargEq, ← hPyEq, vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul] at hc
      have := (vkCad3d_bv64_sle_iff hB3 hPyR).mp hc; exact hBoxF (by omega)
    apply vkCad3d_wp_load64 lbmz; c0_hfast_nogrp
    · rw [hScBv, ← hMargEq, ← hPzEq, vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_mul] at hc
      have := (vkCad3d_bv64_sle_iff hPzR hB4).mp hc; exact hBoxF (by omega)
    apply vkCad3d_wp_load64 lbMz; c0_hfast_nogrp
    · rw [hScBv, ← hMargEq, ← hPzEq, vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul] at hc
      have := (vkCad3d_bv64_sle_iff hB5 hPzR).mp hc; exact hBoxF (by omega)
    rename_i h0 h1 h2 h3 h4
    rw [hScBv, ← hMargEq, ← hPxEq, vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_mul] at h0
    rw [hScBv, ← hMargEq, ← hPxEq, vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul] at h1
    rw [hScBv, ← hMargEq, ← hPyEq, vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_mul] at h2
    rw [hScBv, ← hMargEq, ← hPyEq, vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul] at h3
    rw [hScBv, ← hMargEq, ← hPzEq, vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_mul] at h4
    rw [hScBv, ← hMargEq, ← hPzEq, vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul] at hc
    have := mt (vkCad3d_bv64_sle_iff hPxR hB0).mpr (by rw [h0]; decide)
    have := mt (vkCad3d_bv64_sle_iff hB1 hPxR).mpr (by rw [h1]; decide)
    have := mt (vkCad3d_bv64_sle_iff hPyR hB2).mpr (by rw [h2]; decide)
    have := mt (vkCad3d_bv64_sle_iff hB3 hPyR).mpr (by rw [h3]; decide)
    have := mt (vkCad3d_bv64_sle_iff hPzR hB4).mpr (by rw [h4]; decide)
    have := mt (vkCad3d_bv64_sle_iff hB5 hPzR).mpr (by rw [hc]; decide)
    exact hR1 (by
      unfold vkCad3dPtInConvexPrimBool; simp only [hPreFalse, hk0, beq_self_eq_true, ↓reduceIte]
      exact decide_eq_true ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · -- Non-box: `SPHERE` (`3`) or `CYLINDER` (`1`)
    have hkNe0 : a.kind ≠ vkCad3dPrimBox := fun h0 => hc (by rw [h0]; rfl)
    apply vkCad3d_wp_load64 lcx; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lcy; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lcz; c0_hfast_nogrp
    · -- Case `SPHERE` (`kind = 3`)
      have hk3 : a.kind = vkCad3dPrimSphere := by
        have := congrArg BitVec.toNat hc; rw [hkN] at this; exact this
      have hSphB := gl_sph_bounds haVal hSc1 hScM hM0 hMM
        ⟨hPtB'.1, hPtB'.2.1⟩ ⟨hPtB'.2.2.1, hPtB'.2.2.2.1⟩ ⟨hPtB'.2.2.2.2.1, hPtB'.2.2.2.2.2⟩
      apply vkCad3d_wp_load64 lr1; c0_hfast_nogrp
      · rw [← hMargEq] at hc
        have hGe := (vkCad3d_bv64_sle_iff hr1R hMargR).mp hc
        exact hR0 (by
          unfold vkCad3dPtInConvexPrimBool
          simp only [hPreFalse, hk3, show (vkCad3dPrimSphere == vkCad3dPrimBox) = false by decide,
            beq_self_eq_true, ↓reduceIte]; exact decide_eq_false (by omega))
      have hMLt : margin.toInt < a.r1 := by
        rw [← hMargEq] at hc
        have := mt (vkCad3d_bv64_sle_iff hr1R hMargR).mpr (by rw [hc]; decide); omega
      apply vkCad3d_wp_load64 lr1; c0_hfast_nogrp
      · rw [hScBv, ← hMargEq, ← hPxEq, ← hPyEq, ← hPzEq] at hc
        simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
        have hLt := (vkCad3d_bv64_slt_iff hSphB.1 hSphB.2).mp hc
        exact hR1 (by
          unfold vkCad3dPtInConvexPrimBool
          simp only [hPreFalse, hk3, show (vkCad3dPrimSphere == vkCad3dPrimBox) = false by decide,
            beq_self_eq_true, ↓reduceIte]; exact decide_eq_true ⟨hMLt, hLt⟩)
      · rw [hScBv, ← hMargEq, ← hPxEq, ← hPyEq, ← hPzEq] at hc
        simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
        have hGe := vkCad3d_bv64_slt_false hSphB.1 hSphB.2 hc
        exact hR0 (by
          unfold vkCad3dPtInConvexPrimBool
          simp only [hPreFalse, hk3, show (vkCad3dPrimSphere == vkCad3dPrimBox) = false by decide,
            beq_self_eq_true, ↓reduceIte]; exact decide_eq_false (by omega))
    · -- Case `CYLINDER` (`kind = 1`)
      have hk1 : a.kind = vkCad3dPrimCylinder := by
        have := congrArg BitVec.toNat hc; rw [hkN] at this; exact this
      have hCylB := gl_cyl_bounds haVal hk1 hSc1 hScM hM0 hMM
        ⟨hPtB'.1, hPtB'.2.1⟩ ⟨hPtB'.2.2.1, hPtB'.2.2.2.1⟩ ⟨hPtB'.2.2.2.2.1, hPtB'.2.2.2.2.2⟩
      have hSaBv : BitVec.ofNat 64 a.frameScale = BitVec.ofInt 64 (a.frameScale : Int) := rfl
      apply vkCad3d_wp_load64 lr1; c0_hfast_nogrp
      · rw [← hMargEq] at hc
        have hGe := (vkCad3d_bv64_sle_iff hr1R hMargR).mp hc
        exact hR0 (by
          unfold vkCad3dPtInConvexPrimBool
          simp only [hPreFalse, hk1, show (vkCad3dPrimCylinder == vkCad3dPrimBox) = false by decide,
            show (vkCad3dPrimCylinder == vkCad3dPrimSphere) = false by decide,
            beq_self_eq_true, ↓reduceIte]; exact decide_eq_false (by omega))
      have hMLt : margin.toInt < a.r1 := by
        rw [← hMargEq] at hc
        have := mt (vkCad3d_bv64_sle_iff hr1R hMargR).mpr (by rw [hc]; decide); omega
      apply vkCad3d_wp_load64 lsc; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lwx; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lwy; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lwz; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lz0; c0_hfast_nogrp
      · rw [hScBv, hSaBv, ← hMargEq, ← hPxEq, ← hPyEq, ← hPzEq] at hc
        simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
        have hLe := (vkCad3d_bv64_sle_iff hCylB.2.2.2.2.2.1 hCylB.2.2.2.2.2.2.1).mp hc
        exact hR0 (by
          unfold vkCad3dPtInConvexPrimBool
          simp only [hPreFalse, hk1, show (vkCad3dPrimCylinder == vkCad3dPrimBox) = false by decide,
            show (vkCad3dPrimCylinder == vkCad3dPrimSphere) = false by decide,
            beq_self_eq_true, ↓reduceIte]; exact decide_eq_false (by omega))
      apply vkCad3d_wp_load64 lz1; c0_hfast_nogrp
      · rw [hScBv, hSaBv, ← hMargEq, ← hPxEq, ← hPyEq, ← hPzEq] at hc
        simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
        have hGe := (vkCad3d_bv64_sle_iff hCylB.2.2.2.2.2.2.2.1 hCylB.2.2.2.2.2.1).mp hc
        exact hR0 (by
          unfold vkCad3dPtInConvexPrimBool
          simp only [hPreFalse, hk1, show (vkCad3dPrimCylinder == vkCad3dPrimBox) = false by decide,
            show (vkCad3dPrimCylinder == vkCad3dPrimSphere) = false by decide,
            beq_self_eq_true, ↓reduceIte]; exact decide_eq_false (by omega))
      rename_i hLz0
      rw [hScBv, hSaBv, ← hMargEq, ← hPxEq, ← hPyEq, ← hPzEq] at hLz0 hc
      simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]
        at hLz0 hc
      have hLzLo : (scBv.toNat : Int) * (a.frameScale : Int) * (a.z0 + margin.toInt) <
          (px.toInt - (scBv.toNat : Int) * a.cx) * a.wx +
          (py.toInt - (scBv.toNat : Int) * a.cy) * a.wy +
          (pz.toInt - (scBv.toNat : Int) * a.cz) * a.wz := by
        have := mt (vkCad3d_bv64_sle_iff hCylB.2.2.2.2.2.1 hCylB.2.2.2.2.2.2.1).mpr
          (by rw [hLz0]; decide); omega
      have hLzHi : (px.toInt - (scBv.toNat : Int) * a.cx) * a.wx +
          (py.toInt - (scBv.toNat : Int) * a.cy) * a.wy +
          (pz.toInt - (scBv.toNat : Int) * a.cz) * a.wz <
          (scBv.toNat : Int) * (a.frameScale : Int) * (a.z1 - margin.toInt) := by
        have := mt (vkCad3d_bv64_sle_iff hCylB.2.2.2.2.2.2.2.1 hCylB.2.2.2.2.2.1).mpr
          (by rw [hc]; decide); omega
      apply vkCad3d_wp_load64 lux; c0_hfast_nogrp
      apply vkCad3d_wp_load64 luy; c0_hfast_nogrp
      apply vkCad3d_wp_load64 luz; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lvx; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lvy; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lvz; c0_hfast_nogrp
      let dx := px.toInt - (scBv.toNat : Int) * a.cx
      let dy := py.toInt - (scBv.toNat : Int) * a.cy
      let dz := pz.toInt - (scBv.toNat : Int) * a.cz
      let lx := dx * a.ux + dy * a.uy + dz * a.uz
      let ly := dx * a.vx + dy * a.vy + dz * a.vz
      let lim := (scBv.toNat : Int) * (a.frameScale : Int) * (a.r1 - margin.toInt)
      have hLimPos := hCylB.2.2.2.2.2.2.2.2.2 hMLt
      have hLxEq : (px - scBv * BitVec.ofInt 64 a.cx) * BitVec.ofInt 64 a.ux +
          (py - scBv * BitVec.ofInt 64 a.cy) * BitVec.ofInt 64 a.uy +
          (pz - scBv * BitVec.ofInt 64 a.cz) * BitVec.ofInt 64 a.uz = BitVec.ofInt 64 lx := by
        rw [hScBv, ← hPxEq, ← hPyEq, ← hPzEq]
        simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]; rfl
      have hLyEq : (px - scBv * BitVec.ofInt 64 a.cx) * BitVec.ofInt 64 a.vx +
          (py - scBv * BitVec.ofInt 64 a.cy) * BitVec.ofInt 64 a.vy +
          (pz - scBv * BitVec.ofInt 64 a.cz) * BitVec.ofInt 64 a.vz = BitVec.ofInt 64 ly := by
        rw [hScBv, ← hPxEq, ← hPyEq, ← hPzEq]
        simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]; rfl
      apply wp_join_group (ts := [i64]) (P := fun (axBv, ()) ml => m = ml ∧ axBv.toNat = lx.natAbs)
      · rintro _Jax ⟨axBv, ⟨⟩⟩ _ ⟨rfl, hAxN⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
        apply wp_join_group (ts := [i64])
          (P := fun (ayBv, ()) ml => m = ml ∧ ayBv.toNat = ly.natAbs)
        · rintro _Jay ⟨ayBv, ⟨⟩⟩ _ ⟨rfl, hAyN⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
          have hArEq : scBv * BitVec.ofNat 64 a.frameScale * (BitVec.ofInt 64 a.r1 - margin) =
              BitVec.ofInt 64 lim := by
            rw [hScBv, hSaBv, ← hMargEq]
            simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul]; rfl
          have hArN : (BitVec.ofInt 64 lim).toNat = lim.natAbs :=
            gl_bv64_nonneg_abs hCylB.2.2.2.2.2.2.2.2.1 (by omega)
          have hArMod : (scBv.toNat * (a.frameScale % 2 ^ 64) % 2 ^ 64 *
              (BitVec.ofInt 64 a.r1 - margin).toNat) % 2 ^ 64 = lim.natAbs := by
            have h1 := congrArg BitVec.toNat hArEq
            rw [BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat, hArN] at h1
            exact h1
          have hSqIff : (axBv.toNat * axBv.toNat + ayBv.toNat * ayBv.toNat <
              (BitVec.ofInt 64 lim).toNat * (BitVec.ofInt 64 lim).toNat) ↔
              lx * lx + ly * ly < lim * lim := by
            rw [hAxN, hAyN, hArN, gl_int_sq_eq_natAbs lx, gl_int_sq_eq_natAbs ly,
              gl_int_sq_eq_natAbs lim]
            omega
          apply vkCad3d_wp_load64 lr1; c0_hfast_nogrp
          · rw [show (2 ^ 64 - margin.toNat + (BitVec.ofInt 64 a.r1).toNat) % 2 ^ 64 =
              (BitVec.ofInt 64 a.r1 - margin).toNat from (BitVec.toNat_sub _ _).symm,
              hArMod] at hc
            have hGe : lim.natAbs ≤ lx.natAbs := by rw [← hAxN]; omega
            have hSqGe : lim.natAbs * lim.natAbs ≤ lx.natAbs * lx.natAbs := Nat.mul_le_mul hGe hGe
            exact hR0 (by
              unfold vkCad3dPtInConvexPrimBool
              simp only [hPreFalse, hk1,
                show (vkCad3dPrimCylinder == vkCad3dPrimBox) = false by decide,
                show (vkCad3dPrimCylinder == vkCad3dPrimSphere) = false by decide,
                beq_self_eq_true, ↓reduceIte]
              exact decide_eq_false fun h => by
                have := hSqIff.mpr h.2.2.2; rw [hAxN, hAyN, hArN] at this; omega)
          · rw [show (2 ^ 64 - margin.toNat + (BitVec.ofInt 64 a.r1).toNat) % 2 ^ 64 =
              (BitVec.ofInt 64 a.r1 - margin).toNat from (BitVec.toNat_sub _ _).symm,
              hArMod] at hc
            have hGe : lim.natAbs ≤ ly.natAbs := by rw [← hAyN]; omega
            have hSqGe : lim.natAbs * lim.natAbs ≤ ly.natAbs * ly.natAbs := Nat.mul_le_mul hGe hGe
            exact hR0 (by
              unfold vkCad3dPtInConvexPrimBool
              simp only [hPreFalse, hk1,
                show (vkCad3dPrimCylinder == vkCad3dPrimBox) = false by decide,
                show (vkCad3dPrimCylinder == vkCad3dPrimSphere) = false by decide,
                beq_self_eq_true, ↓reduceIte]
              exact decide_eq_false fun h => by
                have := hSqIff.mpr h.2.2.2; rw [hAxN, hAyN, hArN] at this; omega)
          rename_i hAxLt0
          rw [show (2 ^ 64 - margin.toNat + (BitVec.ofInt 64 a.r1).toNat) % 2 ^ 64 =
            (BitVec.ofInt 64 a.r1 - margin).toNat from (BitVec.toNat_sub _ _).symm,
            hArMod] at hAxLt0 hc
          have hAxLt : axBv.toNat < (BitVec.ofInt 64 lim).toNat := by rw [hArN]; omega
          have hAyLt : ayBv.toNat < (BitVec.ofInt 64 lim).toNat := by rw [hArN]; omega
          apply wp_call_of_spec; apply hUmul; dsimp only [vals, Arg.val, vkCad3dUmul64HiSpec]
          c0_hfast_nogrp
          apply wp_call_of_spec; apply hUmul; dsimp only [vals, Arg.val, vkCad3dUmul64HiSpec]
          c0_hfast_nogrp
          let p1Lo := axBv * axBv
          let p2Lo := ayBv * ayBv
          let slo := p1Lo + p2Lo
          let cry : Nat := if slo.toNat < p1Lo.toNat then 1 else 0
          have hSloMod : (axBv.toNat * axBv.toNat + ayBv.toNat * ayBv.toNat) % 2 ^ 64 =
              slo.toNat := by
            dsimp only [slo, p1Lo, p2Lo]
            rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, Nat.mod_add_mod,
              Nat.add_mod_mod]
          have hP1LoMod : axBv.toNat * axBv.toNat % 2 ^ 64 = p1Lo.toNat :=
            (BitVec.toNat_mul axBv axBv).symm
          apply wp_join_group (ts := [i64]) (P := fun (crBv, ()) ml =>
            m = ml ∧ crBv = BitVec.ofNat 64 cry)
          · rintro _Jcr ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
            apply wp_call_of_spec; apply hUmul; dsimp only [vals, Arg.val, vkCad3dUmul64HiSpec]
            rw [hArEq]
            have hMain := gl_u128_sum_sq_lt_bound (ax := axBv) (ay := ayBv)
              (ar := BitVec.ofInt 64 lim) (by rw [hArN]; omega) hAxLt hAyLt
            have hShiMod : (vkCad3dUmul64Hi axBv.toNat axBv.toNat +
                vkCad3dUmul64Hi ayBv.toNat ayBv.toNat + cry) % 2 ^ 64 =
                (BitVec.ofNat 64 (vkCad3dUmul64Hi axBv.toNat axBv.toNat) +
                 BitVec.ofNat 64 (vkCad3dUmul64Hi ayBv.toNat ayBv.toNat) +
                 BitVec.ofNat 64 cry).toNat := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_add_mod, Nat.add_mod_mod]
            have hRhiMod : vkCad3dUmul64Hi (BitVec.ofInt 64 lim).toNat (BitVec.ofInt 64 lim).toNat
                % 2 ^ 64 = (BitVec.ofNat 64 (vkCad3dUmul64Hi (BitVec.ofInt 64 lim).toNat
                  (BitVec.ofInt 64 lim).toNat)).toNat := (BitVec.toNat_ofNat _ 64).symm
            have hRloMod : (BitVec.ofInt 64 lim).toNat * (BitVec.ofInt 64 lim).toNat % 2 ^ 64 =
                (BitVec.ofInt 64 lim * BitVec.ofInt 64 lim).toNat := (BitVec.toNat_mul _ _).symm
            c0_hfast_nogrp
            · rw [hShiMod, hRhiMod] at hc
              exact hR1 (by
                unfold vkCad3dPtInConvexPrimBool
                simp only [hPreFalse, hk1,
                  show (vkCad3dPrimCylinder == vkCad3dPrimBox) = false by decide,
                  show (vkCad3dPrimCylinder == vkCad3dPrimSphere) = false by decide,
                  beq_self_eq_true, ↓reduceIte]
                exact decide_eq_true ⟨hMLt, hLzLo, hLzHi, hSqIff.mp (hMain.mp (Or.inl hc))⟩)
            · rename_i _ hEq
              rw [hSloMod, hRloMod] at hc
              exact hR1 (by
                unfold vkCad3dPtInConvexPrimBool
                simp only [hPreFalse, hk1,
                  show (vkCad3dPrimCylinder == vkCad3dPrimBox) = false by decide,
                  show (vkCad3dPrimCylinder == vkCad3dPrimSphere) = false by decide,
                  beq_self_eq_true, ↓reduceIte]
                exact decide_eq_true ⟨hMLt, hLzLo, hLzHi, hSqIff.mp (hMain.mp (Or.inr ⟨hEq, hc⟩))⟩)
            · rename_i hNotLt hEq
              rw [hShiMod, hRhiMod] at hNotLt; rw [hSloMod, hRloMod] at hc
              exact hR0 (by
                unfold vkCad3dPtInConvexPrimBool
                simp only [hPreFalse, hk1,
                  show (vkCad3dPrimCylinder == vkCad3dPrimBox) = false by decide,
                  show (vkCad3dPrimCylinder == vkCad3dPrimSphere) = false by decide,
                  beq_self_eq_true, ↓reduceIte]
                exact decide_eq_false fun h => by
                  rcases hMain.mpr (hSqIff.mpr h.2.2.2) with h1 | ⟨_, h2⟩
                  · exact hNotLt h1
                  · exact hc h2)
            · rename_i hNotLt
              rw [hShiMod, hRhiMod] at hNotLt
              exact hR0 (by
                unfold vkCad3dPtInConvexPrimBool
                simp only [hPreFalse, hk1,
                  show (vkCad3dPrimCylinder == vkCad3dPrimBox) = false by decide,
                  show (vkCad3dPrimCylinder == vkCad3dPrimSphere) = false by decide,
                  beq_self_eq_true, ↓reduceIte]
                exact decide_eq_false fun h => by
                  rcases hMain.mpr (hSqIff.mpr h.2.2.2) with h1 | ⟨h2, _⟩
                  · exact hNotLt h1
                  · exact hc h2)
          · intro _Jcr hJcr; c0_hfast_nogrp
            · rw [hSloMod, hP1LoMod] at hc
              exact hJcr _ _ ⟨rfl, by dsimp only [cry]; simp only [hc, ↓reduceIte]; rfl⟩
            · rw [hSloMod, hP1LoMod] at hc
              exact hJcr _ _ ⟨rfl, by dsimp only [cry]; simp only [hc, ↓reduceIte]; rfl⟩
        · intro _Jay hJay; c0_hfast_nogrp
          · rw [hLyEq] at hc ⊢
            have hNeg := (vkCad3d_bv64_slt_iff hCylB.2.2.2.2.1 h0R).mp hc
            exact hJay _ _ ⟨rfl, gl_bv64_neg_abs hCylB.2.2.2.2.1 hNeg⟩
          · rw [hLyEq] at hc ⊢
            have hGe := vkCad3d_bv64_slt_false hCylB.2.2.2.2.1 h0R hc
            exact hJay _ _ ⟨rfl, gl_bv64_nonneg_abs hCylB.2.2.2.2.1
              (by dsimp only [ly, dx, dy, dz] at hGe ⊢; omega)⟩
      · intro _Jax hJax; c0_hfast_nogrp
        · rw [hLxEq] at hc ⊢
          have hNeg := (vkCad3d_bv64_slt_iff hCylB.2.2.2.1 h0R).mp hc
          exact hJax _ _ ⟨rfl, gl_bv64_neg_abs hCylB.2.2.2.1 hNeg⟩
        · rw [hLxEq] at hc ⊢
          have hGe := vkCad3d_bv64_slt_false hCylB.2.2.2.1 h0R hc
          exact hJax _ _ ⟨rfl, gl_bv64_nonneg_abs hCylB.2.2.2.1
            (by dsimp only [lx, dx, dy, dz] at hGe ⊢; omega)⟩
    · -- Unreachable (`a.kind ∉ {0, 1, 3}`)
      rename_i hNe3
      have hkNe3 : a.kind ≠ vkCad3dPrimSphere := fun h3 => hNe3 (by rw [h3]; rfl)
      have hkNe1 : a.kind ≠ vkCad3dPrimCylinder := fun h1 => hc (by rw [h1]; rfl)
      rcases haVal.2 with h | h | h
      · exact absurd h.1 hkNe0
      · exact absurd h.1 hkNe3
      · exact absurd h.1 hkNe1

#assert_std3 vkCad3d_pt_in_convex_prim_wp

/-! ## 3. Function `19`: `vkCad3d_pbt_push_i64_wp` -/

/-- 19. `brep_vkcad3d_pbt_push_i64`: exact signed `i64` base-`2^32` limb encoder. -/
public theorem vkCad3d_pbt_push_i64_wp (Γ : Env) :
    ∀ xs m Q X, vkCad3dPbtPushI64Spec xs m Q X →
      Func.wp Γ brep_vkcad3d_pbt_push_i64.body xs m Q X := by
  dsimp [brep_vkcad3d_pbt_push_i64, vkCad3dPbtPushI64Spec]
  rintro ⟨arPtr, vBv, outPtr, ⟨⟩⟩ m Q X ⟨limbsPtr, tmpPtr, limbs, cap, R, hMem, hQ⟩
  dsimp only at hMem hQ
  let res := vkCad3dPbtPushI64 limbs vBv.toInt
  have hHold : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 5#64) → (rc = 1#64 ↔ res.1.length ≤ cap) →
      (rc = 1#64 → (VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr res.1 cap ⋆
        VkCad3dPbtNumAt outPtr res.2 ⋆ R) m') →
      (rc ≠ 1#64 → m' = m) → Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  obtain ⟨mA, mR, huA, hdjA, ⟨hLenLe, hCap60, hLimNe, hArC⟩, hRm⟩ := sep_iff.mp (fperm% hMem :
    (VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr limbs cap ⋆ (VkCad3dWord64Slots outPtr 4 ⋆ R)) m)
  have hFull : (cell64 arPtr limbsPtr ⋆ cell64 (arPtr + 8#64) (BitVec.ofNat 64 limbs.length) ⋆
      cell64 (arPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ cell64 (arPtr + 24#64) tmpPtr ⋆
      VkCad3dWord64ArrayAt limbsPtr limbs ⋆
      VkCad3dWord64Slots (limbsPtr + BitVec.ofNat 64 (8 * limbs.length)) (cap - limbs.length) ⋆
      VkCad3dWord64Slots outPtr 4 ⋆ R) m := by
    have h1 := sep_iff.mpr ⟨mA, mR, huA, hdjA, hArC, hRm⟩; fperm h1
  have lLimP := loadVal_cell64 (fperm% hFull : (cell64 arPtr _ ⋆ _) m)
  have lPos := loadVal_cell64 (fperm% hFull : (cell64 (arPtr + 8#64) _ ⋆ _) m)
  have lCap := loadVal_cell64 (fperm% hFull : (cell64 (arPtr + 16#64) _ ⋆ _) m)
  have hPosN := vkCad3d_bv64_ofNat_toNat (by omega : limbs.length < 2 ^ 64)
  have hCapN := vkCad3d_bv64_ofNat_toNat (by omega : cap < 2 ^ 64)
  have h0R : vkCad3dInI64 0 := ⟨by decide, by decide⟩
  have hvR : vkCad3dInI64 vBv.toInt := by
    have := vBv.le_toInt; have := vBv.toInt_lt; unfold vkCad3dInI64; omega
  have hvEq : BitVec.ofInt 64 vBv.toInt = vBv := @BitVec.ofInt_toInt 64 vBv
  unfold Func.wp brep_vkcad3d_pbt_push_i64_body
  c0_hfast_nogrp
  apply vkCad3d_wp_load64 lPos; c0_hfast_nogrp
  apply vkCad3d_wp_load64 lCap; c0_hfast_nogrp
  · -- Case `v == 0`
    have hv0 : vBv.toInt = 0 := by rw [hc]; rfl
    have hRes0 : res = (limbs, { off := limbs.length, len := 0, neg := 0, pad := 0 }) := by
      dsimp only [res, vkCad3dPbtPushI64, vkCad3dPbtLimbsOfI64]; simp [hv0]
    obtain ⟨s0, s1, s2, s3, hmOut⟩ := gl_pbtNum_store (p := outPtr)
      { off := limbs.length, len := 0, neg := 0, pad := 0 }
      (by dsimp only; exact ⟨by omega, by decide, by decide, by decide⟩)
      (fperm% hMem : (VkCad3dWord64Slots outPtr 4 ⋆ _) m)
    dsimp only at s0 s1 s2 s3 hmOut
    apply vkCad3d_wp_store64 s0; c0_hfast_nogrp
    apply vkCad3d_wp_store64_arg s1; c0_hfast_nogrp
    apply vkCad3d_wp_store64_arg s2; c0_hfast_nogrp
    apply vkCad3d_wp_store64_arg s3; c0_hfast_nogrp
    exact hHold.val 1#64 _ (Or.inl rfl)
      ⟨fun _ => by rw [hRes0]; exact hLenLe, fun _ => rfl⟩
      (fun _ => by
        rw [hRes0]; dsimp only [Arg.val]
        fperm hmOut) (fun h => absurd rfl h)
  · -- Case `v ≠ 0`
    have hvNe0 : vBv.toInt ≠ 0 := fun h0 => hc (by rw [← hvEq, h0]; rfl)
    let negN : Nat := if vBv.toInt < 0 then 1 else 0
    let magBv : BitVec 64 := if vBv.toInt < 0 then 0#64 - vBv else vBv
    have hMag := gl_pbt_mag_lo_hi vBv hc
    apply wp_join_group (ts := [i64, i64]) (P := fun (nBv, mBv, ()) ml =>
      m = ml ∧ nBv = BitVec.ofNat 64 negN ∧ mBv = magBv)
    · rintro _Jng ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
      let hiN := vBv.toInt.natAbs / 2 ^ 32
      let loN := vBv.toInt.natAbs % 2 ^ 32
      let needN : Nat := if hiN = 0 then 1 else 2
      have hResNe : res = (limbs ++ (if hiN = 0 then [loN] else [loN, hiN]),
          { off := limbs.length, len := needN, neg := negN, pad := 0 }) := by
        dsimp only [res, vkCad3dPbtPushI64, vkCad3dPbtLimbsOfI64, hiN, loN, needN, negN]
        simp only [hvNe0, ↓reduceIte]; split <;> rfl
      have hResLen : res.1.length = limbs.length + needN := by
        rw [hResNe]; dsimp only [needN]; split <;> simp
      apply wp_join_group (ts := [i64]) (P := fun (ndBv, ()) ml =>
        m = ml ∧ ndBv = BitVec.ofNat 64 needN)
      · rintro _Jnd ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
        · omega
        · have hSub : (2 ^ 64 - limbs.length % 2 ^ 64 + cap) % 2 ^ 64 =
              cap - limbs.length := by
            rw [Nat.mod_eq_of_lt (by omega : limbs.length < 2 ^ 64)]
            have h1 : 2 ^ 64 - limbs.length + cap = 2 ^ 64 + (cap - limbs.length) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hNdMod : needN % 2 ^ 64 = needN :=
            Nat.mod_eq_of_lt (by dsimp only [needN]; split <;> decide)
          rw [hSub, hNdMod] at hc
          exact hHold.val 5#64 m (Or.inr rfl)
            (vkCad3d_fail_iff (k := 5) (by decide) (by decide) (by rw [hResLen]; omega))
            (fun h => absurd h (by decide)) (fun _ => rfl)
        have hSub : (2 ^ 64 - limbs.length % 2 ^ 64 + cap) % 2 ^ 64 =
            cap - limbs.length := by
          rw [Nat.mod_eq_of_lt (by omega : limbs.length < 2 ^ 64)]
          have h1 : 2 ^ 64 - limbs.length + cap = 2 ^ 64 + (cap - limbs.length) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hNdMod : needN % 2 ^ 64 = needN :=
          Nat.mod_eq_of_lt (by dsimp only [needN]; split <;> decide)
        rw [hSub, hNdMod] at hc
        have hFit : limbs.length + needN ≤ cap := by omega
        have hUn0 := gl_word64_slots_uncons (base := limbsPtr) (n := limbs.length) (cap := cap)
          (by dsimp only [needN] at hFit; split at hFit <;> omega)
        rw [hUn0] at hFull
        obtain ⟨m1, m2, hu1, hdj1, ⟨_, hC0⟩, hR0'⟩ := sep_iff.mp (fperm% hFull :
          ((fun mx => ∃ w, cell64 (limbsPtr + BitVec.ofNat 64 (8 * limbs.length)) w mx) ⋆ _) m)
        have hLoBv : (magBv &&& BitVec.ofNat 64 0xFFFFFFFF) = BitVec.ofNat 64 loN :=
          BitVec.eq_of_toNat_eq (by rw [hMag.2.1, vkCad3d_bv64_ofNat_toNat (by omega)])
        have hHiBv : (magBv >>> (32 : Nat)) = BitVec.ofNat 64 hiN :=
          BitVec.eq_of_toNat_eq (by rw [hMag.2.2, vkCad3d_bv64_ofNat_toNat (by
            have : vBv.toInt.natAbs ≤ 2 ^ 63 := by have := vBv.le_toInt; have := vBv.toInt_lt; omega
            dsimp only [hiN]; omega)])
        obtain ⟨st0, hm0⟩ := store_cell64 (BitVec.ofNat 64 loN)
          (sep_iff.mpr ⟨m1, m2, hu1, hdj1, hC0, hR0'⟩)
        have hAddr0 : limbsPtr + BitVec.ofNat 64 limbs.length * (8 : BitVec 64) =
            limbsPtr + BitVec.ofNat 64 (8 * limbs.length) := by
          rw [show (8 : BitVec 64) = 8#64 from rfl, vkCad3d_bv64_mul_off, hPosN]
        have hLoBv' : (magBv &&& (4294967295 : BitVec 64)) = BitVec.ofNat 64 loN := hLoBv
        apply vkCad3d_wp_load64 lLimP; c0_hfast_nogrp
        rw [hAddr0, hLoBv']; apply vkCad3d_wp_store64 st0; c0_hfast_nogrp
        apply wp_join_group (ts := []) (P := fun () ml =>
          (cell64 arPtr limbsPtr ⋆ cell64 (arPtr + 8#64) (BitVec.ofNat 64 limbs.length) ⋆
           cell64 (arPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ cell64 (arPtr + 24#64) tmpPtr ⋆
           VkCad3dWord64ArrayAt limbsPtr res.1 ⋆
           VkCad3dWord64Slots (limbsPtr + BitVec.ofNat 64 (8 * res.1.length)) (cap - res.1.length) ⋆
           VkCad3dWord64Slots outPtr 4 ⋆ R) ml)
        · rintro _Jhi ⟨⟩ ml hmL; dsimp only [Blocks.get_here]; c0_hfast_nogrp
          obtain ⟨stLen, hmLen⟩ := store_cell64 (BitVec.ofNat 64 res.1.length)
            (fperm% hmL : (cell64 (arPtr + 8#64) _ ⋆ _) ml)
          have hAddLen : BitVec.ofNat 64 limbs.length + BitVec.ofNat 64 needN =
              BitVec.ofNat 64 res.1.length := by
            rw [hResLen]; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, hPosN,
              vkCad3d_bv64_ofNat_toNat (by dsimp only [needN]; split <;> decide),
              vkCad3d_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hAddLen]; apply vkCad3d_wp_store64 stLen
          obtain ⟨sn0, sn1, sn2, sn3, hmNum⟩ := gl_pbtNum_store (p := outPtr)
            { off := limbs.length, len := needN, neg := negN, pad := 0 }
            (by dsimp only; exact ⟨by omega, by dsimp only [needN]; split <;> decide,
                by dsimp only [negN]; split <;> decide, by decide⟩)
            (fperm% hmLen : (VkCad3dWord64Slots outPtr 4 ⋆ _) _)
          dsimp only at sn0 sn1 sn2 sn3 hmNum
          apply vkCad3d_wp_store64 sn0; c0_hfast_nogrp
          apply vkCad3d_wp_store64 sn1; c0_hfast_nogrp
          apply vkCad3d_wp_store64 sn2; c0_hfast_nogrp
          apply vkCad3d_wp_store64_arg sn3; c0_hfast_nogrp
          obtain ⟨mAr, mRest, huF, hdjF, hArF, hRestF⟩ := sep_iff.mp (fperm% hmNum :
            ((cell64 arPtr limbsPtr ⋆ cell64 (arPtr + 8#64) (BitVec.ofNat 64 res.1.length) ⋆
              cell64 (arPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ cell64 (arPtr + 24#64) tmpPtr ⋆
              VkCad3dWord64ArrayAt limbsPtr res.1 ⋆
              VkCad3dWord64Slots (limbsPtr + BitVec.ofNat 64 (8 * res.1.length))
                (cap - res.1.length)) ⋆
             (VkCad3dPbtNumAt outPtr { off := limbs.length, len := needN, neg := negN, pad := 0 } ⋆
              R)) _)
          have hArAt : VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr res.1 cap mAr :=
            ⟨by rw [hResLen]; exact hFit, hCap60, hLimNe, hArF⟩
          have hFin := sep_iff.mpr ⟨mAr, mRest, huF, hdjF, hArAt, hRestF⟩
          exact hHold.val 1#64 _ (Or.inl rfl)
            ⟨fun _ => by rw [hResLen]; exact hFit, fun _ => rfl⟩
            (fun _ => by
              dsimp only [Arg.val]
              rw [hResNe] at hFin ⊢; dsimp only at hFin ⊢; fperm hFin)
            (fun h => absurd rfl h)
        · intro _Jhi hJhi; c0_hfast_nogrp
          · -- `hi != 0`: store `hi` at `pos + 1`
            have hHiNe0 : hiN ≠ 0 := fun h0 => hc (by rw [hHiBv, h0]; rfl)
            have hNd2 : needN = 2 := by dsimp only [needN]; simp [hHiNe0]
            have hRes2 : res.1 = (limbs ++ [loN]) ++ [hiN] := by
              rw [hResNe]; simp [hHiNe0, List.append_assoc]
            have hUn1 := gl_word64_slots_uncons (base := limbsPtr) (n := limbs.length + 1)
              (cap := cap) (by omega)
            rw [hUn1] at hm0
            obtain ⟨m1, m2, hu2, hdj2, ⟨_, hC1⟩, hR1'⟩ := sep_iff.mp (fperm% hm0 :
              ((fun mx => ∃ w, cell64 (limbsPtr + BitVec.ofNat 64 (8 * (limbs.length + 1))) w mx) ⋆
               _) _)
            obtain ⟨st1, hm1⟩ := store_cell64 (BitVec.ofNat 64 hiN)
              (sep_iff.mpr ⟨m1, m2, hu2, hdj2, hC1, hR1'⟩)
            have lLimP1 := loadVal_cell64 (fperm% hm0 : (cell64 arPtr _ ⋆ _) _)
            have hAddr1 : limbsPtr + (BitVec.ofNat 64 limbs.length + (1 : BitVec 64)) *
                (8 : BitVec 64) = limbsPtr + BitVec.ofNat 64 (8 * (limbs.length + 1)) := by
              rw [show (8 : BitVec 64) = 8#64 from rfl, vkCad3d_bv64_mul_off, BitVec.toNat_add,
                hPosN, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
            apply vkCad3d_wp_load64 lLimP1; c0_hfast_nogrp
            rw [hAddr1, hHiBv]; apply vkCad3d_wp_store64 st1; c0_hfast_nogrp
            apply hJhi; rw [hRes2]
            rw [gl_word64_arr_snoc, gl_word64_arr_snoc, List.length_append, List.length_singleton,
              List.length_append, List.length_singleton]
            have hLoLt : loN < 2 ^ 64 := by dsimp only [loN]; omega
            have hHiLt : hiN < 2 ^ 64 := by
              have : vBv.toInt.natAbs ≤ 2 ^ 63 := by
                have := vBv.le_toInt; have := vBv.toInt_lt; omega
              dsimp only [hiN]; omega
            have hP0 : (cell64 (limbsPtr + BitVec.ofNat 64 (8 * limbs.length))
                (BitVec.ofNat 64 loN)) =
                (fun mx => loN < 2 ^ 64 ∧ cell64 (limbsPtr + BitVec.ofNat 64 (8 * limbs.length))
                  (BitVec.ofNat 64 loN) mx) := by
              funext mx; exact propext ⟨fun h => ⟨hLoLt, h⟩, fun h => h.2⟩
            have hP1 : (cell64 (limbsPtr + BitVec.ofNat 64 (8 * (limbs.length + 1)))
                (BitVec.ofNat 64 hiN)) =
                (fun mx => hiN < 2 ^ 64 ∧
                  cell64 (limbsPtr + BitVec.ofNat 64 (8 * (limbs.length + 1)))
                    (BitVec.ofNat 64 hiN) mx) := by
              funext mx; exact propext ⟨fun h => ⟨hHiLt, h⟩, fun h => h.2⟩
            rw [← hP0, ← hP1]
            have hAdd2 : limbs.length + 1 + 1 = limbs.length + 2 := by omega
            rw [hAdd2] at hm1
            simp only [List.length_append, List.length_singleton, hAdd2]
            fperm hm1
          · -- `hi == 0`: single limb
            have hHi0 : hiN = 0 := by
              have := congrArg BitVec.toNat hc; rw [hHiBv, vkCad3d_bv64_ofNat_toNat (by
                have : vBv.toInt.natAbs ≤ 2 ^ 63 := by
                  have := vBv.le_toInt; have := vBv.toInt_lt; omega
                dsimp only [hiN]; omega)] at this; exact this
            have hRes1 : res.1 = limbs ++ [loN] := by rw [hResNe]; simp [hHi0]
            apply hJhi; rw [hRes1, gl_word64_arr_snoc, List.length_append, List.length_singleton]
            have hLoLt : loN < 2 ^ 64 := by dsimp only [loN]; omega
            have hP0 : (cell64 (limbsPtr + BitVec.ofNat 64 (8 * limbs.length))
                (BitVec.ofNat 64 loN)) =
                (fun mx => loN < 2 ^ 64 ∧ cell64 (limbsPtr + BitVec.ofNat 64 (8 * limbs.length))
                  (BitVec.ofNat 64 loN) mx) := by
              funext mx; exact propext ⟨fun h => ⟨hLoLt, h⟩, fun h => h.2⟩
            rw [← hP0]; fperm hm0
      · intro _Jnd hJnd; c0_hfast_nogrp
        · have hHiNe0 : hiN ≠ 0 := fun h0 => hc (by
            rw [show (magBv >>> (32 : Nat)) = BitVec.ofNat 64 hiN from
              BitVec.eq_of_toNat_eq (by rw [hMag.2.2, vkCad3d_bv64_ofNat_toNat (by
                have : vBv.toInt.natAbs ≤ 2 ^ 63 := by
                  have := vBv.le_toInt; have := vBv.toInt_lt; omega
                dsimp only [hiN]; omega)]), h0]; rfl)
          exact hJnd _ _ ⟨rfl, by dsimp only [needN]; simp [hHiNe0]⟩
        · have hHi0 : hiN = 0 := by
            have := congrArg BitVec.toNat hc
            rw [show (magBv >>> (32 : Nat)).toNat = hiN from hMag.2.2] at this; exact this
          exact hJnd _ _ ⟨rfl, by dsimp only [needN]; simp [hHi0]⟩
    · intro _Jng hJng; c0_hfast_nogrp
      · rw [← hvEq] at hc
        have hNeg := (vkCad3d_bv64_slt_iff hvR h0R).mp hc
        exact hJng _ _ ⟨rfl, by dsimp only [negN]; simp [hNeg], by dsimp only [magBv]; simp [hNeg]⟩
      · rw [← hvEq] at hc
        have hGe := vkCad3d_bv64_slt_false hvR h0R hc
        exact hJng _ _ ⟨rfl, by dsimp only [negN]; simp [hGe], by dsimp only [magBv]; simp [hGe]⟩

#assert_std3 vkCad3d_pbt_push_i64_wp

end LeanQbe.T.Examples.BRep.Proofs
