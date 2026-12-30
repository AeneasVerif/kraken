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
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrV2OccHelpers
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrV2OccSubWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrV2OccTorusWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10 Ray-Quadric/Surface Occlusion WP Proof (`BRep/Proofs/VKernelHlrV2OccWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`) WP proof for export 19:
`brep_vkhlr_ray_quadric_occlude_wp` (factored over `VKernelHlrV2OccHelpers`,
`VKernelHlrV2OccSubWp`, and `VKernelHlrV2OccTorusWp`).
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

private theorem vk_occ_clip_den_pos (ozl dzl ezLo ezHi : Int) (tNum tDen effSlab : Nat)
    (htd : 1 ≤ tDen) :
    let c := vkHlrClipInterval ozl dzl tNum tDen effSlab ezLo ezHi
    1 ≤ c.2.2.1 ∧ 1 ≤ c.2.2.2.2.2.1 := by
  have hPost : ∀ (em : Bool) (pa qa acl pb qb bcl : Nat), 1 ≤ qa → 1 ≤ qb →
      let r := if em = true then (true, pa, qa, acl, pb, qb, bcl, 0)
        else if pa * qb > pb * qa then (true, pa, qa, acl, pb, qb, bcl, 0)
        else if pa * qb = pb * qa then
          if acl ≠ 0 ∧ bcl ≠ 0 then (false, pa, qa, acl, pb, qb, bcl, 1)
          else (true, pa, qa, acl, pb, qb, bcl, 0)
        else (false, pa, qa, acl, pb, qb, bcl, 0)
      1 ≤ r.2.2.1 ∧ 1 ≤ r.2.2.2.2.2.1 := fun em pa qa acl pb qb bcl h1 h2 => by
    dsimp only; cases em
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hg : pa * qb > pb * qa
      · simp only [hg, ↓reduceIte]; omega
      simp only [hg, ↓reduceIte]
      by_cases he : pa * qb = pb * qa
      · simp only [he, ↓reduceIte]; split <;> (dsimp only; omega)
      simp only [he, ↓reduceIte]; omega
    simp only [↓reduceIte]; omega
  unfold vkHlrClipInterval
  by_cases h0 : effSlab = 0
  · simp only [h0, ↓reduceIte]; omega
  simp only [h0, ↓reduceIte]
  by_cases h1 : ezLo > ezHi
  · simp only [h1, ↓reduceIte]; omega
  simp only [h1, ↓reduceIte]
  by_cases h2 : dzl = 0
  · simp only [h2, ↓reduceIte]; omega
  simp only [h2, ↓reduceIte]
  by_cases h3 : dzl > 0
  · simp only [h3, ↓reduceIte]
    by_cases h4 : ezLo > ozl <;> by_cases h5 : ezHi ≤ ozl <;> simp only [h4, h5, ↓reduceIte]
    · omega
    · by_cases h6 : (ezHi - ozl).toNat * tDen < tNum * dzl.toNat <;>
        simp only [h6, ↓reduceIte] <;> exact hPost false _ _ _ _ _ _ (by omega) (by omega)
    · omega
    by_cases h6 : (ezHi - ozl).toNat * tDen < tNum * dzl.toNat <;>
      simp only [h6, ↓reduceIte] <;> exact hPost false _ _ _ _ _ _ (by omega) (by omega)
  simp only [h3, ↓reduceIte]
  by_cases h4 : ozl > ezHi <;> by_cases h5 : ozl ≤ ezLo <;> simp only [h4, h5, ↓reduceIte]
  · omega
  · by_cases h6 : (ozl - ezLo).toNat * tDen < tNum * (-dzl).toNat <;>
      simp only [h6, ↓reduceIte] <;> exact hPost false _ _ _ _ _ _ (by omega) (by omega)
  · omega
  by_cases h6 : (ozl - ezLo).toNat * tDen < tNum * (-dzl).toNat <;>
    simp only [h6, ↓reduceIte] <;> exact hPost false _ _ _ _ _ _ (by omega) (by omega)

private theorem vk_occ_compute_torus_eq (r : VkHlrRayOccInModel) (s : VkHlrSurfModel)
    (hTor : s.kind = vkHlrSurfTorus) :
    let sc : Int := (s.frameScale : Int)
    let rx := r.ox - s.cx; let ry := r.oy - s.cy; let rz := r.oz - s.cz
    let oxl := rx * s.ux + ry * s.uy + rz * s.uz
    let oyl := rx * s.vx + ry * s.vy + rz * s.vz
    let ozl := rx * s.wx + ry * s.wy + rz * s.wz
    let dzl := r.dx * s.wx + r.dy * s.wy + r.dz * s.wz
    let effPair := if r.hasSlab = 0 then (1, -(sc * s.r2), sc * s.r2)
      else (1, max r.zLo (-(sc * s.r2)), min r.zHi (sc * s.r2))
    let clip := vkHlrClipInterval ozl dzl r.tNum r.tDen effPair.1 effPair.2.1 effPair.2.2
    clip.1 = false →
    let pa := clip.2.1; let qa := clip.2.2.1; let acl := clip.2.2.2.1
    let pb := clip.2.2.2.2.1; let qb := clip.2.2.2.2.2.1
    let bcl := clip.2.2.2.2.2.2.1; let aEqB := clip.2.2.2.2.2.2.2
    let o := vkHlrComputeRayOcc r s
    let cIn := oxl * oxl + oyl * oyl - (sc * (s.r1 - s.r2)) * (sc * (s.r1 - s.r2))
    let mc : Bool :=
      if o.coefA = 0 then decide (o.coefC > 0)
      else
        let (dn, nr) := vkHlrUpwardQuadRoots o.coefA o.coefB o.coefC pa qa acl pb qb bcl aEqB
        decide (dn ≠ 0 ∨ (nr = 0 ∧ vkHlrSignQuadRat o.coefA o.coefB o.coefC pa qa = 2 ∧
          vkHlrSignQuadRat o.coefA o.coefB o.coefC pb qb = 2))
    let res : Nat × Nat × Nat :=
      if mc then (0, 1, 0)
      else if dzl ≠ 0 then
        let (num, den) := if dzl < 0 then (ozl, -dzl) else (-ozl, dzl)
        if 0 ≤ num then
          let peq := num.toNat; let qeq := den.toNat
          let ok1 := pa * qeq < peq * qa ∨ (acl ≠ 0 ∧ pa * qeq = peq * qa)
          let ok2 := peq * qb < pb * qeq ∨ (bcl ≠ 0 ∧ peq * qb = pb * qeq)
          let so := vkHlrSignQuadRat o.coefA o.coefB o.coefC peq qeq
          let si := vkHlrSignQuadRat o.coefA o.coefB cIn peq qeq
          if ok1 ∧ ok2 ∧ so ≠ 2 ∧ si ≠ 0 then (1, 0, 1) else (0, 0, 0)
        else (0, 0, 0)
      else if ozl = 0 ∧ o.coefA > 0 then
        let nr1 := (vkHlrUpwardQuadRoots o.coefA o.coefB o.coefC pa qa acl pb qb bcl aEqB).2
        let nr2 := (vkHlrUpwardQuadRoots o.coefA o.coefB cIn pa qa acl pb qb bcl aEqB).2
        let nr := if nr1 > 0 then nr1 else nr2
        if nr > 0 then (1, 0, nr) else (0, 0, 0)
      else (0, 0, 0)
    o.occluded = res.1 ∧ o.discNeg = res.2.1 ∧ o.nRoots = res.2.2 := by
  intro sc rx ry rz oxl oyl ozl dzl effPair clip hNonEmp
    pa qa acl pb qb bcl aEqB o cIn mc res
  let dxl := r.dx * s.ux + r.dy * s.uy + r.dz * s.uz
  let dyl := r.dx * s.vx + r.dy * s.vy + r.dz * s.vz
  have hKindNe : s.kind ≠ vkHlrSurfPlane ∧ s.kind ≠ vkHlrSurfCylinder ∧
      s.kind ≠ vkHlrSurfCone ∧ s.kind ≠ vkHlrSurfSphere := by
    rw [hTor]; decide
  have hCoefs : o.coefA = dxl * dxl + dyl * dyl ∧
      o.coefB = 2 * (oxl * dxl + oyl * dyl) ∧
      o.coefC = oxl * oxl + oyl * oyl - (sc * (s.r1 + s.r2)) * (sc * (s.r1 + s.r2)) := by
    dsimp only [o, vkHlrComputeRayOcc]
    simp only [hKindNe.1, hKindNe.2.1, hKindNe.2.2.1, hKindNe.2.2.2, ↓reduceIte]
    exact ⟨rfl, rfl, rfl⟩
  have hMcEq : (if dxl * dxl + dyl * dyl = 0 then
        decide (oxl * oxl + oyl * oyl - (sc * (s.r1 + s.r2)) * (sc * (s.r1 + s.r2)) > 0)
      else
        let (dn, nr) := vkHlrUpwardQuadRoots (dxl * dxl + dyl * dyl) (2 * (oxl * dxl + oyl * dyl))
          (oxl * oxl + oyl * oyl - (sc * (s.r1 + s.r2)) * (sc * (s.r1 + s.r2)))
          pa qa acl pb qb bcl aEqB
        decide (dn ≠ 0 ∨ (nr = 0 ∧
          vkHlrSignQuadRat (dxl * dxl + dyl * dyl) (2 * (oxl * dxl + oyl * dyl))
            (oxl * oxl + oyl * oyl - (sc * (s.r1 + s.r2)) * (sc * (s.r1 + s.r2))) pa qa = 2 ∧
          vkHlrSignQuadRat (dxl * dxl + dyl * dyl) (2 * (oxl * dxl + oyl * dyl))
            (oxl * oxl + oyl * oyl - (sc * (s.r1 + s.r2)) * (sc * (s.r1 + s.r2))) pb qb = 2))) =
      mc := by
    dsimp only [mc]; simp only [hCoefs.1, hCoefs.2.1, hCoefs.2.2]
  dsimp only [res]
  simp only [hCoefs.1, hCoefs.2.1, hCoefs.2.2]
  dsimp only [o, vkHlrComputeRayOcc]
  simp only [hKindNe.1, hKindNe.2.1, hKindNe.2.2.1, hKindNe.2.2.2, ↓reduceIte]
  simp only [hTor, ↓reduceIte]
  have hQuadPair : ∀ n : Nat,
      (if n > 0 then 1 else 0, 0, n) = (if n > 0 then (1, 0, n) else (0, 0, 0)) := by
    intro n; cases n with
    | zero => rfl
    | succ k => rfl
  dsimp only [clip, effPair, sc, rx, ry, rz, oxl, oyl, ozl, dxl, dyl, dzl,
    pa, qa, acl, pb, qb, bcl, aEqB, cIn] at hNonEmp hMcEq ⊢
  simp only [hNonEmp, Bool.false_eq_true, ↓reduceIte, hMcEq, hQuadPair]
  exact ⟨trivial, trivial, trivial⟩

private theorem vk_occ_compute_lin_eq (r : VkHlrRayOccInModel) (s : VkHlrSurfModel)
    (hNotTor : s.kind ≠ vkHlrSurfTorus) :
    let rx := r.ox - s.cx; let ry := r.oy - s.cy; let rz := r.oz - s.cz
    let ozl := rx * s.wx + ry * s.wy + rz * s.wz
    let dzl := r.dx * s.wx + r.dy * s.wy + r.dz * s.wz
    let clip := vkHlrClipInterval ozl dzl r.tNum r.tDen r.hasSlab r.zLo r.zHi
    clip.1 = false → (vkHlrComputeRayOcc r s).coefA = 0 →
    let pa := clip.2.1; let qa := clip.2.2.1; let acl := clip.2.2.2.1
    let pb := clip.2.2.2.2.1; let qb := clip.2.2.2.2.2.1; let bcl := clip.2.2.2.2.2.2.1
    let o := vkHlrComputeRayOcc r s
    let res : Nat × Nat × Nat :=
      if o.coefB = 0 then (if o.coefC = 0 then (1, 0, 1) else (0, 0, 0))
      else
        let (num, den) := if o.coefB < 0 then (o.coefC, -o.coefB) else (-o.coefC, o.coefB)
        if 0 ≤ num then
          let pr := num.toNat; let qr := den.toNat
          let ok1 := pa * qr < pr * qa ∨ (acl ≠ 0 ∧ pa * qr = pr * qa)
          let ok2 := pr * qb < pb * qr ∨ (bcl ≠ 0 ∧ pr * qb = pb * qr)
          if ok1 ∧ ok2 then (1, 0, 1) else (0, 0, 0)
        else (0, 0, 0)
    o.occluded = res.1 ∧ o.discNeg = res.2.1 ∧ o.nRoots = res.2.2 := by
  intro rx ry rz ozl dzl clip hNonEmp hCa0 pa qa acl pb qb bcl o res
  dsimp only [o, vkHlrComputeRayOcc, res] at hCa0 ⊢
  simp only [hNotTor, ↓reduceIte]
  change (if clip.1 = true then (0, 1, 0) else _).1 = _ ∧
    (if clip.1 = true then (0, 1, 0) else _).2.1 = _ ∧
    (if clip.1 = true then (0, 1, 0) else _).2.2 = _
  rw [hNonEmp]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left hCa0]; exact ⟨rfl, rfl, rfl⟩

private theorem vk_occ_compute_gen_eq (r : VkHlrRayOccInModel) (s : VkHlrSurfModel)
    (hNotTor : s.kind ≠ vkHlrSurfTorus) :
    let rx := r.ox - s.cx; let ry := r.oy - s.cy; let rz := r.oz - s.cz
    let ozl := rx * s.wx + ry * s.wy + rz * s.wz
    let dzl := r.dx * s.wx + r.dy * s.wy + r.dz * s.wz
    let clip := vkHlrClipInterval ozl dzl r.tNum r.tDen r.hasSlab r.zLo r.zHi
    clip.1 = false → (vkHlrComputeRayOcc r s).coefA ≠ 0 →
    let pa := clip.2.1; let qa := clip.2.2.1; let acl := clip.2.2.2.1
    let pb := clip.2.2.2.2.1; let qb := clip.2.2.2.2.2.1
    let bcl := clip.2.2.2.2.2.2.1; let aEqB := clip.2.2.2.2.2.2.2
    let o := vkHlrComputeRayOcc r s
    let ap := if o.coefA < 0 then -o.coefA else o.coefA
    let bp := if o.coefA < 0 then -o.coefB else o.coefB
    let cp := if o.coefA < 0 then -o.coefC else o.coefC
    let (dn, nr) := vkHlrUpwardQuadRoots ap bp cp pa qa acl pb qb bcl aEqB
    o.occluded = (if nr > 0 then 1 else 0) ∧ o.discNeg = dn ∧ o.nRoots = nr := by
  intro rx ry rz ozl dzl clip hNonEmp hCaNe0 pa qa acl pb qb bcl aEqB o ap bp cp
  dsimp only [o, vkHlrComputeRayOcc, ap, bp, cp] at hCaNe0 ⊢
  simp only [hNotTor, ↓reduceIte]
  change (if clip.1 = true then (0, 1, 0) else _).1 = _ ∧
    (if clip.1 = true then (0, 1, 0) else _).2.1 = _ ∧
    (if clip.1 = true then (0, 1, 0) else _).2.2 = _
  rw [hNonEmp]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right hCaNe0]
  by_cases hNeg : (vkHlrComputeRayOcc r s).coefA < 0
  · dsimp only [vkHlrComputeRayOcc] at hNeg; simp only [hNeg, ↓reduceIte]; exact ⟨rfl, rfl, rfl⟩
  dsimp only [vkHlrComputeRayOcc] at hNeg; simp only [hNeg, ↓reduceIte]; exact ⟨rfl, rfl, rfl⟩

/-- 23. [EXPORT 19] WP proof for `brep_vkhlr_ray_quadric_occlude`. -/
private theorem vk_occ_range_chk (B : Int) (bN sN : Nat) (hB : (bN : Int) = B)
    (hS : sN = 2 * bN) (hBN : bN < 2 ^ 60) {v : Int} (hvI : vkHlrInI64 v) :
    (((BitVec.ofInt 64 v + BitVec.ofNat 64 bN).toNat > (BitVec.ofNat 64 sN).toNat) →
      ¬ (-B ≤ v ∧ v ≤ B)) ∧
    (¬ ((BitVec.ofNat 64 sN).toNat < (BitVec.ofInt 64 v + BitVec.ofNat 64 bN).toNat) →
      -B ≤ v ∧ v ≤ B) := by
  subst hB
  exact ⟨fun hgt => by rw [BitVec.toNat_add] at hgt; exact vkHlr_v2_range_fail hvI hBN hS hgt,
         fun hle => by rw [BitVec.toNat_add] at hle; exact vkHlr_v2_range_ok hvI hBN hS hle⟩

private theorem vk_bv64_dot3 (a1 a2 a3 b1 b2 b3 : Int) :
    BitVec.ofInt 64 a1 * BitVec.ofInt 64 b1 + BitVec.ofInt 64 a2 * BitVec.ofInt 64 b2 +
      BitVec.ofInt 64 a3 * BitVec.ofInt 64 b3 =
    BitVec.ofInt 64 (a1 * b1 + a2 * b2 + a3 * b3) := by
  rw [vk_bv64_ofInt_mul, vk_bv64_ofInt_mul, vk_bv64_ofInt_mul,
    vk_bv64_ofInt_add, vk_bv64_ofInt_add]

private theorem vk_bv64_sub_dot3 (o1 o2 o3 c1 c2 c3 b1 b2 b3 : Int) :
    (BitVec.ofInt 64 o1 - BitVec.ofInt 64 c1) * BitVec.ofInt 64 b1 +
      (BitVec.ofInt 64 o2 - BitVec.ofInt 64 c2) * BitVec.ofInt 64 b2 +
      (BitVec.ofInt 64 o3 - BitVec.ofInt 64 c3) * BitVec.ofInt 64 b3 =
    BitVec.ofInt 64 ((o1 - c1) * b1 + (o2 - c2) * b2 + (o3 - c3) * b3) := by
  rw [vk_bv64_ofInt_sub, vk_bv64_ofInt_sub, vk_bv64_ofInt_sub, vk_bv64_dot3]

private theorem vk_occ_eff_slab_props {r : VkHlrRayOccInModel} {s : VkHlrSurfModel}
    (hRayOk : VkHlrRayOccOk r s)
    (hSlabOk : r.hasSlab ≠ 0 →
      -vkHlrV2SlabBound ≤ r.zLo ∧ r.zLo ≤ vkHlrV2SlabBound ∧
      -vkHlrV2SlabBound ≤ r.zHi ∧ r.zHi ≤ vkHlrV2SlabBound ∧ r.zLo ≤ r.zHi) :
    let sc : Int := (s.frameScale : Int)
    let ozl := (r.ox - s.cx) * s.wx + (r.oy - s.cy) * s.wy + (r.oz - s.cz) * s.wz
    let dzl := r.dx * s.wx + r.dy * s.wy + r.dz * s.wz
    let effPair :=
      if s.kind = vkHlrSurfTorus then
        let tlim := sc * s.r2
        if r.hasSlab = 0 then (1, -tlim, tlim) else (1, max r.zLo (-tlim), min r.zHi tlim)
      else (r.hasSlab, r.zLo, r.zHi)
    let clip := vkHlrClipInterval ozl dzl r.tNum r.tDen effPair.1 effPair.2.1 effPair.2.2
    (effPair.1 ≠ 0 → -(524288 : Int) ≤ effPair.2.1 ∧ effPair.2.1 ≤ 524288 ∧
      -(524288 : Int) ≤ effPair.2.2 ∧ effPair.2.2 ≤ 524288) ∧
    effPair.1 < 2 ^ 64 ∧
    (clip.2.1 ≤ 2 ^ 24 ∧ clip.2.2.1 ≤ 2 ^ 24 ∧ clip.2.2.2.1 ≤ 1 ∧
      clip.2.2.2.2.1 ≤ 2 ^ 24 ∧ clip.2.2.2.2.2.1 ≤ 2 ^ 24 ∧
      clip.2.2.2.2.2.2.1 ≤ 1 ∧ clip.2.2.2.2.2.2.2 ≤ 1) := by
  intro sc ozl dzl effPair clip
  have hLB := vk_occ_local_bounds hRayOk
  dsimp only at hLB
  rcases hLB with ⟨_, _, _, _, hozl1, hozl2, _, _, _, _, hdzl1, hdzl2,
    _, _, hsr2a, hsr2b, _, _, _, _⟩
  have htn := hRayOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htnM := hRayOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htd := hRayOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htdM := hRayOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl := hRayOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold vkHlrV2TNumMax at htnM; unfold vkHlrV2TDenMax at htdM
  have hEzB : effPair.1 ≠ 0 → -(524288 : Int) ≤ effPair.2.1 ∧ effPair.2.1 ≤ 524288 ∧
      -(524288 : Int) ≤ effPair.2.2 ∧ effPair.2.2 ≤ 524288 := fun hne => by
    dsimp only [effPair, sc] at hne ⊢
    by_cases ht : s.kind = vkHlrSurfTorus
    · rw [ite_eq_left ht] at hne ⊢
      by_cases hs0 : r.hasSlab = 0
      · rw [ite_eq_left hs0]; dsimp only; omega
      rw [ite_eq_right hs0]; dsimp only
      have hS := hSlabOk hs0; unfold vkHlrV2SlabBound at hS
      exact ⟨by rw [Int.max_def]; split <;> omega, by rw [Int.max_def]; split <;> omega,
             by rw [Int.min_def]; split <;> omega, by rw [Int.min_def]; split <;> omega⟩
    rw [ite_eq_right ht] at hne ⊢; dsimp only at hne ⊢
    have hS := hSlabOk hne; unfold vkHlrV2SlabBound at hS; omega
  refine ⟨hEzB, by dsimp only [effPair]; split <;> (try split) <;> omega, ?_⟩
  by_cases hes : effPair.1 = 0
  · dsimp only [clip]; unfold vkHlrClipInterval; rw [ite_eq_left hes]; dsimp only; omega
  have hE := hEzB hes
  exact vk_occ_clip_bounds ⟨hozl1, hozl2⟩ ⟨hdzl1, hdzl2⟩ ⟨htn, htnM⟩ ⟨htd, htdM⟩
    ⟨hE.1, hE.2.1⟩ ⟨hE.2.2.1, hE.2.2.2⟩

private theorem vk_occ_nat_eq {n k : Nat} (hn : n < 2 ^ 64) (hk : k < 2 ^ 64)
    (h : BitVec.ofNat 64 n = BitVec.ofNat 64 k) : n = k := by
  have := congrArg BitVec.toNat h
  rwa [vk_bv64_ofNat_toNat hn, vk_bv64_ofNat_toNat hk] at this

private theorem vk_occ_torus_sro_props {r : VkHlrRayOccInModel} {s : VkHlrSurfModel}
    (hSV : VkHlrSurfV2Valid s) (hTor : s.kind = vkHlrSurfTorus)
    (hsr1b : (s.frameScale : Int) * s.r1 ≤ 16384)
    (hsr2b : (s.frameScale : Int) * s.r2 ≤ 16384) :
    let sc : Int := (s.frameScale : Int)
    let o := vkHlrComputeRayOcc r s
    1 ≤ sc * (s.r1 + s.r2) ∧ sc * (s.r1 + s.r2) ≤ 2 ^ 60 ∧ 0 ≤ o.coefA := by
  intro sc o
  rcases hSV with ⟨_, _, hs1N, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTorB⟩
  have ⟨hr2Pos, hr2Lt⟩ := hTorB hTor
  have hCaTor : o.coefA =
      (r.dx * s.ux + r.dy * s.uy + r.dz * s.uz) * (r.dx * s.ux + r.dy * s.uy + r.dz * s.uz) +
      (r.dx * s.vx + r.dy * s.vy + r.dz * s.vz) * (r.dx * s.vx + r.dy * s.vy + r.dz * s.vz) := by
    dsimp only [o, vkHlrComputeRayOcc]; rw [hTor]; rfl
  have hSqNn : ∀ z : Int, 0 ≤ z * z := fun z =>
    match Int.le_total z 0 with
    | Or.inl h => Int.mul_nonneg_of_nonpos_of_nonpos h h
    | Or.inr h => Int.mul_nonneg h h
  exact ⟨Int.mul_pos (by omega) (by omega), by dsimp only [sc]; rw [Int.mul_add]; omega,
    by rw [hCaTor]; exact Int.add_nonneg (hSqNn _) (hSqNn _)⟩

public theorem brep_vkhlr_ray_quadric_occlude_wp (Γ : Env)
    (hCmp : Γ.Has "brep_vkhlr_cmp_mul_u64" brepVkHlrCmpMulU64Spec)
    (hSign : Γ.Has "brep_vkhlr_sign_quad_rat" brepVkHlrSignQuadRatSpec)
    (hQrc : Γ.Has "brep_vkhlr_quad_root_count" brepVkHlrQuadRootCountSpec)
    (hSurf : Γ.Has "brep_vkhlr_check_surf_v2" brepVkHlrCheckSurfV2Spec) :
    ∀ xs m Q X, brepVkHlrRayQuadricOccludeSpec xs m Q X →
      Func.wp Γ brep_vkhlr_ray_quadric_occlude.body xs m Q X := by
  dsimp only [brep_vkhlr_ray_quadric_occlude]
  rintro ⟨rPtr, sPtr, outPtr, ⟨⟩⟩ m Q X ⟨r, s, R, hm, hRoR, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRayRo := vkHlr_rayOccInRoAt_frame hm (fun mR hr => (hRoR mR hr).1)
  have hSurfRo := vkHlr_surfRoAt_frame hm (fun mR hr => (hRoR mR hr).2)
  have hMem : VkHlrHoldQ ((VkHlrRayOccOutSlot outPtr ⋆ R) m) := ⟨hm⟩
  rcases hRayRo with ⟨hoxI, hoyI, hozI, hdxI, hdyI, hdzI, htn64, htd64, hsl64, hzlI, hzhI, _,
    lox, loy, loz, ldx, ldy, ldz, ltn, ltd, lsl, lzl, lzh, _⟩
  have hFail6 : ¬ VkHlrRayOccOk r s → Q (6#64, ()) m := fun hNot =>
    hQ.val 6#64 m (Or.inr rfl) (vkHlr_v2_fail6_iff hNot)
      (fun h => absurd h (by decide)) (fun _ => hMem.val)
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h64N : (64 : BitVec 64).toNat = 64 := rfl; have h4096N : (4096 : BitVec 64).toNat =
    4096 := rfl
  have h0I : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl; have h2I : (2 : BitVec 64) =
    BitVec.ofInt 64 2 := rfl
  apply vk_wp_call1_v hSurf; refine ⟨s, hSurfRo, fun rc hrc hrcIff => ?_⟩; apply vk_wp_jnz_ne
  · intro hNe1; dsimp only [Arg.val] at hNe1; exact hFail6 (fun hv => hNe1 (hrcIff.mpr hv.1))
  intro hEq1; dsimp only [Arg.val] at hEq1; have hSV : VkHlrSurfV2Valid s := hrcIff.mp hEq1
  apply vk_wp_load64 lox; apply vk_wp_add_vi; apply vk_wp_load64 loy
  apply vk_wp_add_vi; apply vk_wp_load64 loz; apply vk_wp_add_vi; apply vk_wp_load64 ldx
  apply vk_wp_add_vi; apply vk_wp_load64 ldy; apply vk_wp_add_vi; apply vk_wp_load64 ldz
  apply vk_wp_add_vi; apply vk_wp_load64 ltn; apply vk_wp_add_vi; apply vk_wp_load64 ltd
  apply vk_wp_add_vi; apply vk_wp_load64 lsl; apply vk_wp_add_vi; apply vk_wp_load64 lzl
  apply vk_wp_add_vi; apply vk_wp_load64 lzh
  have hChkC
    := fun v (hvI : vkHlrInI64 v) => vk_occ_range_chk vkHlrV2CoordBound 1024 2048 rfl rfl (by
      decide) hvI
  have hChkD
    := fun v (hvI : vkHlrInI64 v) => vk_occ_range_chk vkHlrV2DirBound 64 128 rfl rfl (by decide) hvI
  apply vk_wp_add_vi; apply vk_wp_jnz_ugt
  · intro h; exact hFail6 (fun hv => (hChkC _ hoxI).1 h ⟨hv.2.1, hv.2.2.1⟩)
  intro hox'; have hoxB := (hChkC _ hoxI).2 hox'
  apply vk_wp_add_vi; apply vk_wp_jnz_ugt
  · intro h; exact hFail6 (fun hv => (hChkC _ hoyI).1 h ⟨hv.2.2.2.1, hv.2.2.2.2.1⟩)
  intro hoy'; have hoyB := (hChkC _ hoyI).2 hoy'
  apply vk_wp_add_vi; apply vk_wp_jnz_ugt
  · intro h; exact hFail6 (fun hv => (hChkC _ hozI).1 h ⟨hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1⟩)
  intro hoz'; have hozB := (hChkC _ hozI).2 hoz'
  apply vk_wp_add_vi; apply vk_wp_jnz_ugt
  · intro h
    exact hFail6 (fun hv => (hChkD _ hdxI).1 h ⟨hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1⟩)
  intro hdx'; have hdxB := (hChkD _ hdxI).2 hdx'
  apply vk_wp_add_vi; apply vk_wp_jnz_ugt
  · intro h; exact hFail6 (fun hv => (hChkD _ hdyI).1 h
      ⟨hv.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.1⟩)
  intro hdy'; have hdyB := (hChkD _ hdyI).2 hdy'
  apply vk_wp_add_vi; apply vk_wp_jnz_ugt
  · intro h; exact hFail6 (fun hv => (hChkD _ hdzI).1 h
      ⟨hv.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
  intro hdz'; have hdzB := (hChkD _ hdzI).2 hdz'
  apply vk_wp_or_vv; apply vk_wp_or_vv; apply vk_wp_jnz_eq
  · intro hZero; dsimp only [Arg.val] at hZero
    rcases (vkHlr_v2_or3_eq_zero_iff hdxI hdyI hdzI).mp hZero with ⟨hx0, hy0, hz0⟩
    exact hFail6 (fun hv => by
      rcases hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h | h <;> omega)
  intro hNz'; dsimp only [Arg.val] at hNz'
  have hNz : r.dx ≠ 0 ∨ r.dy ≠ 0 ∨ r.dz ≠ 0 := by
    by_cases hx : r.dx = 0 <;> by_cases hy : r.dy = 0 <;> by_cases hz : r.dz = 0
    · exact absurd ((vkHlr_v2_or3_eq_zero_iff hdxI hdyI hdzI).mpr ⟨hx, hy, hz⟩) hNz'
    all_goals omega
  apply vk_wp_jnz_ult
  · intro h; dsimp only [Arg.val] at h; rw [vk_bv64_ofNat_toNat htn64, h1N] at h
    exact hFail6 (fun hv => by have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
  intro htn1'; dsimp only [Arg.val] at htn1'
  rw [vk_bv64_ofNat_toNat htn64, h1N] at htn1'
  apply vk_wp_jnz_ugt
  · intro h; dsimp only [Arg.val] at h; rw [vk_bv64_ofNat_toNat htn64, h4096N] at h
    exact hFail6 (fun hv => by
      have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold vkHlrV2TNumMax at this
      omega)
  intro htnM'; dsimp only [Arg.val] at htnM'
  rw [vk_bv64_ofNat_toNat htn64, h4096N] at htnM'
  apply vk_wp_jnz_ult
  · intro h; dsimp only [Arg.val] at h; rw [vk_bv64_ofNat_toNat htd64, h1N] at h
    exact hFail6 (fun hv => by
      have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
  intro htd1'; dsimp only [Arg.val] at htd1'
  rw [vk_bv64_ofNat_toNat htd64, h1N] at htd1'
  apply vk_wp_jnz_ugt
  · intro h; dsimp only [Arg.val] at h; rw [vk_bv64_ofNat_toNat htd64, h64N] at h
    exact hFail6 (fun hv => by
      have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold vkHlrV2TDenMax at this; omega)
  intro htdM'; dsimp only [Arg.val] at htdM'
  rw [vk_bv64_ofNat_toNat htd64, h64N] at htdM'
  apply vk_wp_jnz_ugt
  · intro h; dsimp only [Arg.val] at h
    rw [vk_bv64_ofNat_toNat hsl64, h1N] at h
    exact hFail6 (fun hv => by
      have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
  intro hslLe'; dsimp only [Arg.val] at hslLe'
  rw [vk_bv64_ofNat_toNat hsl64, h1N] at hslLe'
  apply vk_wp_join_id (ts := [])
    (P := fun () m' => m = m' ∧ (r.hasSlab ≠ 0 →
      -vkHlrV2SlabBound ≤ r.zLo ∧ r.zLo ≤ vkHlrV2SlabBound ∧
      -vkHlrV2SlabBound ≤ r.zHi ∧ r.zHi ≤ vkHlrV2SlabBound ∧
      r.zLo ≤ r.zHi))
  · rintro ⟨⟩ m' ⟨rfl, hSlabOk⟩
    have hRayOk : VkHlrRayOccOk r s :=
      ⟨hSV, hoxB.1, hoxB.2, hoyB.1, hoyB.2, hozB.1, hozB.2,
       hdxB.1, hdxB.2, hdyB.1, hdyB.2, hdzB.1, hdzB.2, hNz,
       by omega, by unfold vkHlrV2TNumMax; omega,
       by omega, by unfold vkHlrV2TDenMax; omega, by omega, hSlabOk⟩
    -- 2. Load surface fields & compute local coordinates
    rcases hSurfRo with ⟨⟨_, hk32, hfs64, _⟩, _, lkind, lfs, lcx, lcy,
      lcz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1, lr2⟩
    apply vk_wp_add_vi; apply vk_wp_load32 lkind; apply vk_wp_zext32
    apply vk_wp_add_vi; apply vk_wp_load64 lfs
    apply vk_wp_add_vi; apply vk_wp_load64 lcx; apply vk_wp_sub_vv
    apply vk_wp_add_vi; apply vk_wp_load64 lcy; apply vk_wp_sub_vv
    apply vk_wp_add_vi; apply vk_wp_load64 lcz; apply vk_wp_sub_vv
    repeat (first | apply vk_wp_add_vi | apply vk_wp_mul_vv |
      apply vk_wp_add_vv | apply vk_wp_load64 lux |
      apply vk_wp_load64 luy | apply vk_wp_load64 luz |
      apply vk_wp_load64 lvx | apply vk_wp_load64 lvy |
      apply vk_wp_load64 lvz | apply vk_wp_load64 lwx |
      apply vk_wp_load64 lwy | apply vk_wp_load64 lwz |
      apply vk_wp_load64 lr1 | apply vk_wp_load64 lr2)
    let sc : Int := (s.frameScale : Int)
    let rx := r.ox - s.cx; let ry := r.oy - s.cy; let rz := r.oz - s.cz
    let oxl := rx * s.ux + ry * s.uy + rz * s.uz
    let oyl := rx * s.vx + ry * s.vy + rz * s.vz
    let ozl := rx * s.wx + ry * s.wy + rz * s.wz
    let dxl := r.dx * s.ux + r.dy * s.uy + r.dz * s.uz
    let dyl := r.dx * s.vx + r.dy * s.vy + r.dz * s.vz
    let dzl := r.dx * s.wx + r.dy * s.wy + r.dz * s.wz
    have hKindBv : (BitVec.ofNat 32 s.kind).zeroExtend 64 =
        BitVec.ofNat 64 s.kind := by
      apply BitVec.eq_of_toNat_eq
      rw [vkHlr_v2_zext32_toNat hk32, vk_bv64_ofNat_toNat (by omega)]
    rw [hKindBv, show BitVec.ofNat 64 s.frameScale = BitVec.ofInt 64 sc
      from (BitVec.ofInt_natCast 64 s.frameScale).symm,
      vk_bv64_sub_dot3, vk_bv64_sub_dot3, vk_bv64_sub_dot3,
      vk_bv64_dot3, vk_bv64_dot3, vk_bv64_dot3]
    have hLB := vk_occ_local_bounds hRayOk; dsimp only at hLB
    rcases hLB with ⟨_, _, _, _, hozl1, hozl2, _, _, _, _, hdzl1, hdzl2,
      _, hsr1b, hsr2a, hsr2b, _, _, _, _⟩
    let effPair := if s.kind = vkHlrSurfTorus then
        if r.hasSlab = 0 then (1, -(sc * s.r2), sc * s.r2)
        else (1, max r.zLo (-(sc * s.r2)), min r.zHi (sc * s.r2))
      else (r.hasSlab, r.zLo, r.zHi)
    let effSlab := effPair.1; let ezLo := effPair.2.1
    let ezHi := effPair.2.2
    let clip := vkHlrClipInterval ozl dzl r.tNum r.tDen effSlab ezLo ezHi
    let emptyIv := clip.1; let pa := clip.2.1; let qa := clip.2.2.1
    let acl := clip.2.2.2.1; let pb := clip.2.2.2.2.1
    let qb := clip.2.2.2.2.2.1; let bcl := clip.2.2.2.2.2.2.1
    let aEqB := clip.2.2.2.2.2.2.2; let o := vkHlrComputeRayOcc r s
    apply vk_wp_join_id (ts := [i64, i64, i64])
      (P := fun (esBv, zloBv, zhiBv, ()) m1 =>
        m = m1 ∧ esBv = BitVec.ofNat 64 effSlab ∧
        zloBv = BitVec.ofInt 64 ezLo ∧ zhiBv = BitVec.ofInt 64 ezHi)
    · rintro ⟨esBv, zloBv, zhiBv, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨hEzB, hEff64, hpaB, hqaB, haclB, hpbB, hqbB, hbclB, haeqB⟩ :=
        vk_occ_eff_slab_props hRayOk hSlabOk
      have ⟨hqa1, hqb1⟩ :=
        vk_occ_clip_den_pos ozl dzl ezLo ezHi r.tNum r.tDen effSlab
          (by omega)
      apply vk_occ_clip_wp hCmp ⟨hozl1, hozl2⟩ ⟨hdzl1, hdzl2⟩
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hEff64 hEzB
      apply vk_wp_join_id (ts := [i64, i64, i64])
        (P := fun (caBv, cbBv, ccBv, ()) m3 =>
          m = m3 ∧ caBv = BitVec.ofInt 64 o.coefA ∧
          cbBv = BitVec.ofInt 64 o.coefB ∧ ccBv = BitVec.ofInt 64 o.coefC)
      · rintro ⟨caBv, cbBv, ccBv, ⟨⟩⟩ m3 ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨hcaB', hcbB', hccB', hcInB⟩ := vk_occ_coef_bounds hRayOk
        change -(2 ^ 60 : Int) ≤ o.coefA ∧ o.coefA ≤ 2 ^ 60 at hcaB'
        change -(2 ^ 60 : Int) ≤ o.coefB ∧ o.coefB ≤ 2 ^ 60 at hcbB'
        change -(2 ^ 60 : Int) ≤ o.coefC ∧ o.coefC ≤ 2 ^ 60 at hccB'
        obtain ⟨hOcc64, hDn64, hNr64⟩ := vk_occ_out_bounds r s
        apply vk_wp_join_id (ts := [i64, i64, i64])
          (P := fun (occBv, dnBv, nrBv, ()) m4 =>
            m = m4 ∧ occBv = BitVec.ofNat 64 o.occluded ∧
            dnBv = BitVec.ofNat 64 o.discNeg ∧
            nrBv = BitVec.ofNat 64 o.nRoots)
        · rintro ⟨occBv, dnBv, nrBv, ⟨⟩⟩ m4 ⟨rfl, rfl, rfl, rfl⟩
          apply vk_store_rayOccOutSlot_cont o hOcc64
            (by dsimp only [o, vkHlrComputeRayOcc]; omega)
            (by unfold vkHlrInI64; exact ⟨by omega, by omega⟩)
            (by unfold vkHlrInI64; exact ⟨by omega, by omega⟩)
            (by unfold vkHlrInI64; exact ⟨by omega, by omega⟩)
            hDn64 hNr64 (by dsimp only [o, vkHlrComputeRayOcc]; decide)
            hMem.val
          dsimp only; intro ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 m8 hm8Eq hm8
          apply vk_wp_store64_at rfl rfl ok0; apply vk_wp_add_vi
          apply vk_wp_store64_at rfl rfl ok1; apply vk_wp_add_vi
          apply vk_wp_store64_at rfl rfl ok2; apply vk_wp_add_vi
          apply vk_wp_store64_at rfl rfl ok3; apply vk_wp_add_vi
          apply vk_wp_store64_at rfl rfl ok4; apply vk_wp_add_vi
          apply vk_wp_store64_at rfl rfl ok5; apply vk_wp_add_vi
          apply vk_wp_store64_at rfl rfl ok6; apply vk_wp_add_vi
          apply vk_wp_store64_imm_at
            (show (0 : BitVec 64) = BitVec.ofNat 64 o.pad from rfl) rfl ok7
          rw [← hm8Eq]
          exact hQ.val 1#64 m8 (Or.inl rfl) ⟨fun _ => hRayOk, fun _ => rfl⟩
            (fun _ => hm8) (fun h => absurd rfl h)
        intro J4 hJ4; apply vk_wp_jnz_ne
        · intro hEmp'; dsimp only [Arg.val] at hEmp'
          have hEmp : emptyIv = true := by
            dsimp only [emptyIv] at *
            cases hE : clip.1 <;> rw [hE] at hEmp' <;> simp at hEmp' ⊢
          apply hJ4 _ m; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
            (dsimp only [o, vkHlrComputeRayOcc, vals, Arg.val]
             rw [ite_eq_left hEmp]; rfl)
        intro hNonEmp'; dsimp only [Arg.val] at hNonEmp'
        have hNonEmp : emptyIv = false := by
          dsimp only [emptyIv] at *
          cases hE : clip.1 <;> rw [hE] at hNonEmp' <;> simp at hNonEmp' ⊢
        apply vk_wp_join_fwd3 hJ4; intro J4 hJ4; apply vk_wp_jnz_eq
        · intro hTor'
          have hTor : s.kind = vkHlrSurfTorus :=
            vk_occ_nat_eq (by omega) (by decide) hTor'
          obtain ⟨hsroPos, hsroLe, hCaNn⟩ :=
            vk_occ_torus_sro_props (r := r) hSV hTor hsr1b hsr2b
          repeat (first | apply vk_wp_add_vv | apply vk_wp_sub_vv |
            apply vk_wp_mul_vv)
          simp only [vk_bv64_ofInt_add, vk_bv64_ofInt_sub,
            vk_bv64_ofInt_mul]
          have hTorRes := vk_occ_compute_torus_eq r s hTor
            (by dsimp only [emptyIv, clip, effSlab, ezLo, ezHi,
                  effPair] at hNonEmp; rw [ite_eq_left hTor] at hNonEmp
                exact hNonEmp)
          dsimp only at hTorRes
          have hClipTor : clip = vkHlrClipInterval ozl dzl r.tNum
              r.tDen (if r.hasSlab = 0 then (1, -(sc * s.r2), sc * s.r2)
                else (1, max r.zLo (-(sc * s.r2)),
                  min r.zHi (sc * s.r2))).1
              (if r.hasSlab = 0 then (1, -(sc * s.r2), sc * s.r2)
                else (1, max r.zLo (-(sc * s.r2)),
                  min r.zHi (sc * s.r2))).2.1
              (if r.hasSlab = 0 then (1, -(sc * s.r2), sc * s.r2)
                else (1, max r.zLo (-(sc * s.r2)),
                  min r.zHi (sc * s.r2))).2.2 := by
            dsimp only [clip, effSlab, ezLo, ezHi, effPair]
            rw [ite_eq_left hTor]
          rw [← hClipTor] at hTorRes
          exact vk_occ_torus_miss_wp hCmp hSign hQrc hCaNn hcaB'.2
            hcbB' hccB' hpaB hqa1 hqaB hpbB hqb1 hqbB haclB hbclB
            haeqB (vk_occ_torus_body_wp hCmp hSign hQrc
              ⟨hozl1, hozl2⟩ ⟨hdzl1, hdzl2⟩ hCaNn hcaB'.2 hcbB' hccB'
              hcInB hsroPos hsroLe hpaB hqaB hpbB hqbB haclB hbclB
              haeqB (hJ4 (_, _, _, ()) m ⟨rfl,
                congrArg (BitVec.ofNat 64) hTorRes.1.symm,
                congrArg (BitVec.ofNat 64) hTorRes.2.1.symm,
                congrArg (BitVec.ofNat 64) hTorRes.2.2.symm⟩))
        intro hNotTor'
        have hNotTor : s.kind ≠ vkHlrSurfTorus := fun h =>
          hNotTor' (by dsimp only [Arg.val]; rw [h]; rfl)
        have hClipNT : clip = vkHlrClipInterval ozl dzl r.tNum
            r.tDen r.hasSlab r.zLo r.zHi := by
          dsimp only [clip, effSlab, ezLo, ezHi, effPair]
          rw [ite_eq_right hNotTor]
        have hNonEmpNT : (vkHlrClipInterval ozl dzl r.tNum r.tDen
            r.hasSlab r.zLo r.zHi).1 = false := by
          rw [← hClipNT]; exact hNonEmp
        apply vk_wp_join_fwd3 hJ4; intro J4 hJ4; apply vk_wp_jnz_eq
        · intro hCa0'; dsimp only [Arg.val] at hCa0'; rw [h0I] at hCa0'
          have hCa0 : o.coefA = 0 :=
            (vk_bv64_ofInt_eq_iff ⟨by omega, by omega⟩
              ⟨by decide, by decide⟩).mp hCa0'
          have hLinRes := vk_occ_compute_lin_eq r s hNotTor
            hNonEmpNT hCa0
          dsimp only at hLinRes; rw [← hClipNT] at hLinRes
          exact vk_occ_lin_wp hCmp hcbB' hccB' hpaB hqaB hpbB hqbB
            haclB hbclB (hJ4 (_, _, _, ()) m ⟨rfl,
              congrArg (BitVec.ofNat 64) hLinRes.1.symm,
              congrArg (BitVec.ofNat 64) hLinRes.2.1.symm,
              congrArg (BitVec.ofNat 64) hLinRes.2.2.symm⟩)
        intro hCaNe0'; dsimp only [Arg.val] at hCaNe0'
        rw [h0I] at hCaNe0'
        have hCaNe0 : o.coefA ≠ 0 := fun h0 => hCaNe0' (by rw [h0])
        have hGenRes := vk_occ_compute_gen_eq r s hNotTor
          hNonEmpNT hCaNe0
        dsimp only at hGenRes; rw [← hClipNT] at hGenRes
        exact vk_occ_gen_quad_wp hCmp hSign hQrc hCaNe0 hcaB'
          hcbB' hccB' hpaB hqaB hpbB hqbB haclB hbclB haeqB
          (hJ4 (_, _, _, ()) m ⟨rfl,
            congrArg (BitVec.ofNat 64) hGenRes.1.symm,
            congrArg (BitVec.ofNat 64) hGenRes.2.1.symm,
            congrArg (BitVec.ofNat 64) hGenRes.2.2.symm⟩)
      -- Group 3 entry: (ca, cb, cc)
      intro J3 hJ3; apply vk_wp_jnz_eq
      · intro h0'; have hk0 : s.kind = vkHlrSurfPlane :=
          vk_occ_nat_eq (by omega) (by decide) h0'
        apply hJ3 _ m; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (dsimp only [o, vkHlrComputeRayOcc, vals, Arg.val]
           rw [ite_eq_left hk0]; try rfl)
      intro hne0'
      have hkne0 : s.kind ≠ vkHlrSurfPlane := fun h =>
        hne0' (by dsimp only [Arg.val]; rw [h]; rfl)
      apply vk_wp_join_fwd3 hJ3; intro J3 hJ3; apply vk_wp_jnz_eq
      · intro h1'; have hk1 : s.kind = vkHlrSurfCylinder :=
          vk_occ_nat_eq (by omega) (by decide) h1'
        repeat (first | apply vk_wp_mul_vv | apply vk_wp_add_vv |
          apply vk_wp_sub_vv | apply vk_wp_mul_iv)
        apply hJ3 _ m; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (dsimp only [o, vkHlrComputeRayOcc, vals, Arg.val, sc, rx,
             ry, rz, oxl, oyl, ozl, dxl, dyl, dzl]
           rw [ite_eq_right hkne0, ite_eq_left hk1]
           simp only [h2I, vk_bv64_ofInt_mul, vk_bv64_ofInt_add,
             vk_bv64_ofInt_sub])
      intro hne1'
      have hkne1 : s.kind ≠ vkHlrSurfCylinder := fun h =>
        hne1' (by dsimp only [Arg.val]; rw [h]; rfl)
      apply vk_wp_join_fwd3 hJ3; intro J3 hJ3; apply vk_wp_jnz_eq
      · intro h2'; have hk2 : s.kind = vkHlrSurfCone :=
          vk_occ_nat_eq (by omega) (by decide) h2'
        repeat (first | apply vk_wp_mul_vv | apply vk_wp_add_vv |
          apply vk_wp_sub_vv | apply vk_wp_mul_iv)
        apply hJ3 _ m; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (dsimp only [o, vkHlrComputeRayOcc, vals, Arg.val, sc, rx,
             ry, rz, oxl, oyl, ozl, dxl, dyl, dzl]
           rw [ite_eq_right hkne0, ite_eq_right hkne1,
             ite_eq_left hk2]
           simp only [h2I, vk_bv64_ofInt_mul, vk_bv64_ofInt_add,
             vk_bv64_ofInt_sub])
      intro hne2'
      have hkne2 : s.kind ≠ vkHlrSurfCone := fun h =>
        hne2' (by dsimp only [Arg.val]; rw [h]; rfl)
      apply vk_wp_join_fwd3 hJ3; intro J3 hJ3; apply vk_wp_jnz_eq
      · intro h3'; have hk3 : s.kind = vkHlrSurfSphere :=
          vk_occ_nat_eq (by omega) (by decide) h3'
        repeat (first | apply vk_wp_mul_vv | apply vk_wp_add_vv |
          apply vk_wp_sub_vv | apply vk_wp_mul_iv)
        apply hJ3 _ m; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (dsimp only [o, vkHlrComputeRayOcc, vals, Arg.val, sc,
             rx, ry, rz, oxl, oyl, ozl, dxl, dyl, dzl]
           rw [ite_eq_right hkne0, ite_eq_right hkne1,
             ite_eq_right hkne2, ite_eq_left hk3]
           simp only [h2I, vk_bv64_ofInt_mul, vk_bv64_ofInt_add,
             vk_bv64_ofInt_sub])
      intro hne3'
      have hkne3 : s.kind ≠ vkHlrSurfSphere := fun h =>
        hne3' (by dsimp only [Arg.val]; rw [h]; rfl)
      repeat (first | apply vk_wp_mul_vv | apply vk_wp_add_vv |
        apply vk_wp_sub_vv | apply vk_wp_mul_iv)
      apply hJ3 _ m; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        (dsimp only [o, vkHlrComputeRayOcc, vals, Arg.val, sc,
           rx, ry, rz, oxl, oyl, ozl, dxl, dyl, dzl]
         rw [ite_eq_right hkne0, ite_eq_right hkne1,
           ite_eq_right hkne2, ite_eq_right hkne3]
         simp only [h2I, vk_bv64_ofInt_mul, vk_bv64_ofInt_add,
           vk_bv64_ofInt_sub])
    -- Group 1 entry: effective axial slab
    intro J1 hJ1; apply vk_wp_jnz_eq
    · intro hTor'; have hTor : s.kind = vkHlrSurfTorus :=
        vk_occ_nat_eq (by omega) (by decide) hTor'
      apply vk_wp_mul_vv; rw [vk_bv64_ofInt_mul]
      apply vk_wp_join_fwd3 hJ1; intro J1 hJ1; apply vk_wp_jnz_eq
      · intro hSl0'; have hSl0 : r.hasSlab = 0 :=
          vk_occ_nat_eq hsl64 (by decide) hSl0'
        apply vk_wp_sub_iv; apply hJ1 _ m
        refine ⟨rfl, ?_, ?_, ?_⟩
        · dsimp only [effSlab, effPair, vals, Arg.val]; rw [ite_eq_left hTor, ite_eq_left hSl0]; rfl
        · dsimp only [ezLo, effPair, vals, Arg.val]
          rw [ite_eq_left hTor, ite_eq_left hSl0, vk_bv64_ofInt_neg]
        dsimp only [ezHi, effPair, vals, Arg.val]; rw [ite_eq_left hTor, ite_eq_left hSl0]
      intro hSlNe0'
      have hSlNe0 : r.hasSlab ≠ 0 := fun h =>
        hSlNe0' (by dsimp only [Arg.val]; rw [h]; rfl)
      have hS := hSlabOk hSlNe0; unfold vkHlrV2SlabBound at hS
      have hsr2B : 0 ≤ sc * s.r2 ∧ sc * s.r2 ≤ 16384 := ⟨hsr2a, hsr2b⟩
      apply vk_wp_join_id (ts := [i64]) (P := fun (zl1, ()) m1 =>
        m = m1 ∧ zl1 = BitVec.ofInt 64 (max r.zLo (-(sc * s.r2))))
      · rintro ⟨zl1, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        apply vk_wp_join_id (ts := [i64]) (P := fun (zh1, ()) m2 =>
          m = m2 ∧ zh1 = BitVec.ofInt 64 (min r.zHi (sc * s.r2)))
        · rintro ⟨zh1, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
          apply hJ1 _ m; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
            (dsimp only [effSlab, ezLo, ezHi, effPair, vals, Arg.val]
             rw [ite_eq_left hTor, ite_eq_right hSlNe0]
             try rw [show r.hasSlab = 1 by omega])
        intro Jzh hJzh; apply vk_wp_jnz_slt
        · intro hLt'
          have hLt := (vk_bv64_ofInt_slt_true ⟨by omega, by omega⟩
            ⟨by omega, by omega⟩).mp hLt'
          apply hJzh _ m; refine ⟨rfl, ?_⟩
          dsimp only [vals, Arg.val]; congr 1
          exact (Int.min_eq_right (by omega)).symm
        intro hGe'
        have hGe := (vk_bv64_ofInt_slt_false ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩).mp hGe'
        apply hJzh _ m; refine ⟨rfl, ?_⟩
        dsimp only [vals, Arg.val]; congr 1
        exact (Int.min_eq_left hGe).symm
      intro Jzl hJzl
      apply vk_wp_sub_iv; rw [vk_bv64_ofInt_neg]; apply vk_wp_jnz_sgt
      · intro hGt'
        have hGt := (vk_bv64_ofInt_slt_true ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩).mp hGt'
        apply vk_wp_sub_iv; rw [vk_bv64_ofInt_neg]
        apply hJzl _ m; refine ⟨rfl, ?_⟩
        dsimp only [vals, Arg.val]; congr 1
        exact (Int.max_eq_right (by omega)).symm
      intro hLe'
      have hLe := (vk_bv64_ofInt_slt_false ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩).mp hLe'
      apply hJzl _ m; refine ⟨rfl, ?_⟩
      dsimp only [vals, Arg.val]; congr 1
      exact (Int.max_eq_left hLe).symm
    intro hNotTor'
    have hNotTor : s.kind ≠ vkHlrSurfTorus := fun h =>
      hNotTor' (by dsimp only [Arg.val]; rw [h]; rfl)
    apply hJ1 _ m; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      (dsimp only [effSlab, ezLo, ezHi, effPair, vals, Arg.val]
       rw [ite_eq_right hNotTor])
  -- Slab input check entry
  intro Jsl hJsl; apply vk_wp_jnz_ne
  · intro hSlNe0'
    have hSlNe0 : r.hasSlab ≠ 0 := fun h =>
      hSlNe0' (by dsimp only [Arg.val]; rw [h]; rfl)
    have hChkSl := fun v (hvI : vkHlrInI64 v) =>
      vk_occ_range_chk vkHlrV2SlabBound 524288 1048576 rfl rfl
        (by decide) hvI
    apply vk_wp_add_vi; apply vk_wp_jnz_ugt
    · intro h; exact hFail6 (fun hv => (hChkSl _ hzlI).1 h
        ⟨(hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hSlNe0).1,
         (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hSlNe0).2.1⟩)
    intro hzl'; have hzlB := (hChkSl _ hzlI).2 hzl'
    apply vk_wp_add_vi; apply vk_wp_jnz_ugt
    · intro h; exact hFail6 (fun hv => (hChkSl _ hzhI).1 h
        ⟨(hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hSlNe0).2.2.1,
         (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hSlNe0).2.2.2.1⟩)
    intro hzh'; have hzhB := (hChkSl _ hzhI).2 hzh'
    apply vk_wp_jnz_sgt
    · intro hGt'
      have hGt := (vk_bv64_ofInt_slt_true hzhI hzlI).mp hGt'
      exact hFail6 (fun hv => by
        have := (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          hSlNe0).2.2.2.2; omega)
    intro hLe'
    have hLe := (vk_bv64_ofInt_slt_false hzhI hzlI).mp hLe'
    exact hJsl () m ⟨rfl, fun _ =>
      ⟨hzlB.1, hzlB.2, hzhB.1, hzhB.2, hLe⟩⟩
  intro hSl0'; have hSl0 : r.hasSlab = 0 :=
    vk_occ_nat_eq hsl64 (by decide) hSl0'
  exact hJsl () m ⟨rfl, fun h => absurd hSl0 h⟩

#assert_std3 brep_vkhlr_ray_quadric_occlude_wp

end LeanQbe.T.Examples.BRep.Proofs
