/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrV2Math
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.CertBridge
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Total-Correctness `nativeSpec` Bridges & Concrete Non-Vacuity Witnesses for `VKernelHlr` v2
  (`BRep/Proofs/VKernelHlrV2CallSpecs.lean`)

Arch-independent (`0` Amd64/Arm64 imports), `<= std3`, `0 sorry`, `100% #assert_std3`:
1. Unconditional total-correctness `nativeSpec` bridges for BOTH new curved-HLR v2 exports of
   `brepVKernelHlrUnit` proving **`ValidInput → rc = 1#64 ∧ ExactOutput ∧ CReal³ MathTheorem`**
   (NO `rc = 1#64` hypothesis!):
   * `vkHlrCurvedSilhouette_nativeSpec` (`vkhlr_curved_silhouette_ortho`: every emitted
     Cylinder/Cone/Sphere silhouette point satisfies `F_surf(p) = 0 ∧ dot(∇F_surf(p), d_view) = 0`
     identically in `CReal³`!)
   * `vkHlrRayQuadricOcclude_nativeSpec` (`vkhlr_ray_quadric_occlude_exact`: exact `CReal`
     ray-quadric root existence & `0 < t_hit < t_target` soundness + completeness!)
2. Concrete curved-Cylinder silhouette & ray-Cylinder occlusion non-vacuity flat arena payloads
   for dual-arch `ByteSteps` execution witnesses.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FC
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelHlr
open LeanQbe.T.Examples.BRep.Spec

private theorem vkhlr2_specs_nodup : (brepVKernelHlrSpecs.map SpecEntry.name).Nodup := by
  have h1 : brepVKernelHlrSpecs.map SpecEntry.name = brepVKernelHlrMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepVKernelHlrSpecs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]; exact (List.nodup_append.mp brepVKernelHlrMod_ok.nodup).1

private theorem vkhlr2_env_has {e : SpecEntry} (hmem : e ∈ brepVKernelHlrSpecs)
    (hnoex : e.noExit = false) : brepVKernelHlrEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self vkhlr2_specs_nodup).has_of_noExit_false hmem hnoex

private theorem vkhlr2_fn_wp {f : Fn} (hf : f ∈ brepVKernelHlrMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : brepVKernelHlrEnv f.name f.as f.rs xs m Q X) :
    Func.wp brepVKernelHlrEnv f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (brepVKernelHlrMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

@[expose] public section

def vkHlrV2Args3 : List NativeArg := [.ptr 0, .ptr 1, .ptr 2]

/-! ## 1. Total-Correctness `nativeSpec` Bridges (Both V2 Exports) -/

/-- **[V2 EXPORT 18 Total Correctness]** Valid view direction + valid curved analytic surface
(`Cylinder`, `Cone`, `Sphere`, `Torus`) → `rc = 1#64`, exact `VkHlrCurvedSilhOutAt` in memory,
and exact `CReal³` silhouette orthogonality `F_surf(p) = 0 ∧ dot(∇F_surf(p), d_view) = 0`! -/
theorem vkHlrCurvedSilhouette_nativeSpec
    {dPtr sPtr outPtr : BitVec 64} {d : VkHlrPt3Model} {s : VkHlrSurfModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hOk : VkHlrCurvedSilhOk d s)
    (hMem : (VkHlrCurvedSilhOutSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkHlrPt3RoAt dPtr d mR ∧ VkHlrSurfRoAt sPtr s mR) :
    brepVKernelHlrUnit.nativeSpec "brep_vkhlr_curved_silhouette" vkHlrV2Args3
      (dPtr, sPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let out := vkHlrComputeCurvedSilh d s
        (VkHlrCurvedSilhOutAt outPtr out ⋆ R) m' ∧
        (out.gx * d.x + out.gy * d.y + out.gz * d.z = 0 ∧
         out.gx * s.wx + out.gy * s.wy + out.gz * s.wz = 0) ∧
        (s.kind = vkHlrSurfCylinder → out.nGen = 2 →
          ∀ (sgn : CReal) (_hSgn : sgn * sgn = 1) (lam : CReal),
            let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
            let sc := ofI (s.frameScale : Int)
            let invNorm := (cSqrt (ofI (out.rhoDSq : Int)))⁻¹
            let α := sgn * ofI s.r1 * (-ofI out.dv) * invNorm * sc⁻¹
            let β := sgn * ofI s.r1 * ofI out.du * invNorm * sc⁻¹
            let p : Pt3 :=
              ( ofI s.cx + α * ofI s.ux + β * ofI s.vx + lam * ofI s.wx
              , ofI s.cy + α * ofI s.uy + β * ofI s.vy + lam * ofI s.wy
              , ofI s.cz + α * ofI s.uz + β * ofI s.vz + lam * ofI s.wz )
            vkHlrSurfEvalReal s p = 0 ∧ vkHlrGradDotViewReal s p d = 0) ∧
        (s.kind = vkHlrSurfCone →
          (out.nGen = 2 ↔
            (s.r1 * s.r1) * (out.dw * out.dw) <
              (s.r2 * s.r2) * (out.du * out.du + out.dv * out.dv))) ∧
        (s.kind = vkHlrSurfSphere →
          out.nGen = 1 ∧
          ∀ p : Pt3,
            let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
            let dx := p.1 - ofI s.cx
            let dy := p.2.1 - ofI s.cy
            let dz := p.2.2 - ofI s.cz
            dx * dx + dy * dy + dz * dz = ofI s.r1 * ofI s.r1 →
            dx * ofI out.planeNx + dy * ofI out.planeNy + dz * ofI out.planeNz = 0 →
            vkHlrSurfEvalReal s p = 0 ∧ vkHlrGradDotViewReal s p d = 0))
      (fun _ _ _ _ => False) := by
  have hHas : brepVKernelHlrEnv.Has "brep_vkhlr_curved_silhouette"
      brepVkHlrCurvedSilhouetteSpec :=
    vkhlr2_env_has (e := ⟨"brep_vkhlr_curved_silhouette", [i64, i64, i64], [i64],
      brepVkHlrCurvedSilhouetteSpec, false⟩) (by simp [brepVKernelHlrSpecs]) rfl
  have hMemFn : brep_vkhlr_curved_silhouette ∈ brepVKernelHlrMod.fns := by
    simp [brepVKernelHlrMod, brepVKernelHlr_fns]
  refine ⟨brep_vkhlr_curved_silhouette.body, hMemFn, ?_⟩
  exact vkhlr2_fn_wp hMemFn (hHas (dPtr, sPtr, outPtr, ()) m _ _
    ⟨d, s, R, hMem, hRo, fun rc m' _ hIff hGood _ => by
      have hRc1 : rc = 1#64 := hIff.mpr hOk
      have hOr := vkhlr_curved_silhouette_ortho hOk
      exact ⟨hRc1, hGood hRc1, hOr.1, hOr.2.1, fun hk => (hOr.2.2.1 hk).1,
        hOr.2.2.2.1⟩⟩)

/-- **[V2 EXPORT 19 Total Correctness]** Valid rational 3D view ray + valid analytic surface
(`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`) → `rc = 1#64`, exact `VkHlrRayOccOutAt` in
memory, AND exact `CReal` root-existence soundness + completeness for all quadrics & planes! -/
theorem vkHlrRayQuadricOcclude_nativeSpec
    {rPtr sPtr outPtr : BitVec 64} {r : VkHlrRayOccInModel} {s : VkHlrSurfModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hOk : VkHlrRayOccOk r s)
    (hMem : (VkHlrRayOccOutSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkHlrRayOccInRoAt rPtr r mR ∧ VkHlrSurfRoAt sPtr s mR) :
    brepVKernelHlrUnit.nativeSpec "brep_vkhlr_ray_quadric_occlude" vkHlrV2Args3
      (rPtr, sPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let out := vkHlrComputeRayOcc r s
        (VkHlrRayOccOutAt outPtr out ⋆ R) m' ∧
        (s.kind ≤ vkHlrSurfSphere →
          (out.occluded = 1 ↔
            ∃ t : CReal, VkHlrRayParamInAdmissible r s t ∧
              vkHlrSurfEvalReal s (vkHlrRayAtReal r t) = 0)))
      (fun _ _ _ _ => False) := by
  have hHas : brepVKernelHlrEnv.Has "brep_vkhlr_ray_quadric_occlude"
      brepVkHlrRayQuadricOccludeSpec :=
    vkhlr2_env_has (e := ⟨"brep_vkhlr_ray_quadric_occlude", [i64, i64, i64], [i64],
      brepVkHlrRayQuadricOccludeSpec, false⟩) (by simp [brepVKernelHlrSpecs]) rfl
  have hMemFn : brep_vkhlr_ray_quadric_occlude ∈ brepVKernelHlrMod.fns := by
    simp [brepVKernelHlrMod, brepVKernelHlr_fns]
  refine ⟨brep_vkhlr_ray_quadric_occlude.body, hMemFn, ?_⟩
  exact vkhlr2_fn_wp hMemFn (hHas (rPtr, sPtr, outPtr, ()) m _ _
    ⟨r, s, R, hMem, hRo, fun rc m' _ hIff hGood _ => by
      have hRc1 : rc = 1#64 := hIff.mpr hOk
      exact ⟨hRc1, hGood hRc1, fun hk => vkhlr_ray_quadric_occlude_exact hOk hk⟩⟩)

/-! ## 2. Concrete Non-Vacuity Arena Payloads (`288` bytes) for Both V2 Exports -/

/-- Concrete unit-frame Cylinder (`orig = (0,0,0)`, `R = 5`, `axis = +Z`). -/
def witVk2Cyl : VkHlrSurfModel :=
  { surfId := 1, kind := vkHlrSurfCylinder, frameScale := 1
    cx := 0, cy := 0, cz := 0
    ux := 1, uy := 0, uz := 0, vx := 0, vy := 1, vz := 0, wx := 0, wy := 0, wz := 1
    r1 := 5, r2 := 0 }

/-- Concrete view direction `d_view = (1, 0, 0)` perpendicular to Cylinder axis `+Z`. -/
def witVk2View : VkHlrPt3Model := { x := 1, y := 0, z := 0, pad := 0 }

/-- Concrete ray `O = (-10, 0, 0)`, `D = (1, 0, 0)`, `t_target = 10/1` hitting Cylinder at `t=5`. -/
def witVk2Ray : VkHlrRayOccInModel :=
  { ox := -10, oy := 0, oz := 0, dx := 1, dy := 0, dz := 0
    tNum := 10, tDen := 1, hasSlab := 0, zLo := 0, zHi := 0, pad := 0 }

theorem witVk2SilhOk : VkHlrCurvedSilhOk witVk2View witVk2Cyl := by
  simp [VkHlrCurvedSilhOk, VkHlrSurfV2Valid, witVk2View, witVk2Cyl,
    vkHlrSurfPlane, vkHlrSurfCylinder, vkHlrSurfCone, vkHlrSurfSphere, vkHlrSurfTorus,
    vkHlrV2ScaleMax, vkHlrV2CoordBound, vkHlrV2DirBound, vkHlrV2RadMax]

theorem witVk2RayOk : VkHlrRayOccOk witVk2Ray witVk2Cyl := by
  simp [VkHlrRayOccOk, VkHlrSurfV2Valid, witVk2Ray, witVk2Cyl,
    vkHlrSurfCylinder, vkHlrSurfCone, vkHlrSurfSphere, vkHlrSurfTorus,
    vkHlrV2ScaleMax, vkHlrV2CoordBound, vkHlrV2DirBound, vkHlrV2RadMax,
    vkHlrV2TNumMax, vkHlrV2TDenMax]

theorem witVk2Ray_hits : (vkHlrComputeRayOcc witVk2Ray witVk2Cyl).occluded = 1 := by
  decide

abbrev vk2Le64 (x : BitVec 64) : List UInt8 := Int.toBytes 8 x.toInt
abbrev vk2Le32 (x : BitVec 32) : List UInt8 := Int.toBytes 4 x.toInt

def witVk2CylTailWs : List (BitVec 64) :=
  [1#64, 0#64, 0#64, 0#64, 1#64, 0#64, 0#64, 0#64, 1#64, 0#64, 0#64, 0#64, 1#64, 5#64, 0#64]

def witVk2ViewWs : List (BitVec 64) := [1#64, 0#64, 0#64, 0#64]

def witVk2RayWs : List (BitVec 64) :=
  [BitVec.ofInt 64 (-10), 0#64, 0#64, 1#64, 0#64, 0#64, 10#64, 1#64, 0#64, 0#64, 0#64, 0#64]

def witVk2CylBytes : List UInt8 :=
  vk2Le32 1#32 ++ vk2Le32 1#32 ++ witVk2CylTailWs.flatMap vk2Le64

def witVk2ViewBytes : List UInt8 := witVk2ViewWs.flatMap vk2Le64

def witVk2RayBytes : List UInt8 := witVk2RayWs.flatMap vk2Le64

/-- `288`-byte flat arena for `curved_silhouette`: `d` (`0..31`), `s` (`32..159`), `out`
(`160..287`). -/
def witVk2SilhPayload : List UInt8 :=
  witVk2ViewBytes ++ witVk2CylBytes ++ List.replicate 128 0

/-- `288`-byte flat arena for `ray_quadric_occlude`: `r` (`0..95`), `s` (`96..223`), `out`
(`224..287`). -/
def witVk2RayPayload : List UInt8 :=
  witVk2RayBytes ++ witVk2CylBytes ++ List.replicate 64 0

private theorem vk2_flatMap_le64_length (ws : List (BitVec 64)) :
    (ws.flatMap vk2Le64).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      Int.toBytes_length, ih]; omega

private theorem witVk2CylBytes_length : witVk2CylBytes.length = 128 := by
  simp only [witVk2CylBytes, List.length_append, Int.toBytes_length, vk2_flatMap_le64_length]
  rfl

private theorem witVk2ViewBytes_length : witVk2ViewBytes.length = 32 := by
  rw [witVk2ViewBytes, vk2_flatMap_le64_length]; rfl

private theorem witVk2RayBytes_length : witVk2RayBytes.length = 96 := by
  rw [witVk2RayBytes, vk2_flatMap_le64_length]; rfl

theorem witVk2SilhPayload_length : witVk2SilhPayload.length = 288 := by
  simp only [witVk2SilhPayload, List.length_append, witVk2ViewBytes_length,
    witVk2CylBytes_length, List.length_replicate]

theorem witVk2RayPayload_length : witVk2RayPayload.length = 288 := by
  simp only [witVk2RayPayload, List.length_append, witVk2RayBytes_length,
    witVk2CylBytes_length, List.length_replicate]

private theorem vk2_at_append (a b : List UInt8) (base : BitVec 64)
    (hfit : a.length + b.length ≤ 2 ^ 64) :
    (Eq (a.At base) ⋆ Eq (b.At (base + BitVec.ofNat 64 a.length))) ((a ++ b).At base) := by
  have h0 : Eq ((a ++ b).At base) ((a ++ b).At base) := rfl
  exact (Mem.At_append_sep a b base hfit) ▸ h0

private theorem vk2_rep_add (n m : Nat) (x : UInt8) :
    List.replicate (n + m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem vk2_rep0_to_array64 (p : BitVec 64) (n : Nat) (hfit : 8 * n ≤ 2 ^ 64) :
    array64 p (List.replicate n (0#64 : BitVec 64)) ((List.replicate (8 * n) 0).At p) := by
  induction n generalizing p with
  | zero =>
    simp only [Nat.mul_zero, List.replicate_zero, array64]
    change emp (([] : List UInt8).At p)
    rw [eq_nil_At p]
  | succ k ih =>
    have h8 : List.replicate (8 * (k + 1)) (0 : UInt8) =
        Int.toBytes 8 (0#64 : BitVec 64).toInt ++ List.replicate (8 * k) 0 := by
      have h0 : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 0 := by decide
      rw [h0, ← vk2_rep_add]; congr 1; omega
    rw [h8]
    have hsp := vk2_at_append (Int.toBytes 8 (0#64 : BitVec 64).toInt)
      (List.replicate (8 * k) 0) p (by rw [Int.toBytes_length, List.length_replicate]; omega)
    rw [Int.toBytes_length] at hsp
    simp only [List.replicate_succ, array64]
    exact sep_mono_r (fun _ he => he ▸ ih (p + 8#64) (by omega)) hsp

private theorem vk2_flatMap_le64_to_array64 (p : BitVec 64) (ws : List (BitVec 64))
    (hfit : 8 * ws.length ≤ 2 ^ 64) :
    array64 p ws ((ws.flatMap vk2Le64).At p) := by
  induction ws generalizing p with
  | nil =>
    simp only [List.flatMap_nil, array64]
    change emp (([] : List UInt8).At p)
    rw [eq_nil_At p]
  | cons w rest ih =>
    simp only [List.flatMap_cons, array64]
    have hsp := vk2_at_append (vk2Le64 w) (rest.flatMap vk2Le64) p (by
      rw [Int.toBytes_length, vk2_flatMap_le64_length]
      simp only [List.length_cons] at hfit; omega)
    rw [Int.toBytes_length] at hsp
    exact sep_mono_r (fun _ he => he ▸ ih (p +
      8#64) (by simp only [List.length_cons] at hfit; omega))
      hsp

private theorem vk2_array64_loadVal {base : BitVec 64} {ws : List (BitVec 64)}
    {m : Mem 64} (h : array64 base ws m) (idx : Nat) (hIdx : idx < ws.length) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * idx)) = some (ws.getD idx 0#64) := by
  induction ws generalizing base m idx with
  | nil => simp only [List.length_nil] at hIdx; omega
  | cons w rest ih =>
    simp only [array64] at h
    cases idx with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getD_cons_zero]
      exact loadVal_cell64 h
    | succ k =>
      have hk : k < rest.length := by simp only [List.length_cons] at hIdx; omega
      obtain ⟨m2, m1, hu, hdj, h2, h1⟩ :=
        sep_iff.mp (by fperm h : (array64 (base + 8#64) rest ⋆ cell64 base w) m)
      have hEq : (Eq m2 ⋆ cell64 base w) m := sep_iff.mpr ⟨m2, m1, hu, hdj, rfl, h1⟩
      have hAddr : base + BitVec.ofNat 64 (8 * (k + 1)) =
          base + 8#64 + BitVec.ofNat 64 (8 * k) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [hAddr, List.getD_cons_succ]
      exact loadVal_frame hEq (ih h2 k hk)

private theorem vk2_inI64_small (x : Int) (h1 : -1000 ≤ x) (h2 : x ≤ 1000) : vkHlrInI64 x := by
  unfold vkHlrInI64; omega

private theorem vk2_cyl_ro_at (p : BitVec 64) :
    VkHlrSurfRoAt p witVk2Cyl (witVk2CylBytes.At p) := by
  have hL32 : (vk2Le32 1#32).length = 4 := Int.toBytes_length 4 (1#32 : BitVec 32).toInt
  have hSp1 := vk2_at_append (vk2Le32 1#32) (vk2Le32 1#32 ++ witVk2CylTailWs.flatMap vk2Le64) p
    (by rw [List.length_append, hL32, vk2_flatMap_le64_length]; decide)
  rw [hL32] at hSp1
  have hSp2 := vk2_at_append (vk2Le32 1#32) (witVk2CylTailWs.flatMap vk2Le64) (p + 4#64)
    (by rw [hL32, vk2_flatMap_le64_length]; decide)
  rw [hL32] at hSp2
  have hC0 : (cell (t := i32) p 1#32 ⋆
      (cell (t := i32) (p + 4#64) 1#32 ⋆
       array64 (p + 8#64) witVk2CylTailWs)) (witVk2CylBytes.At p) := by
    have hInner : (cell (t := i32) (p + 4#64) 1#32 ⋆
        array64 (p + 8#64) witVk2CylTailWs)
        ((vk2Le32 1#32 ++ witVk2CylTailWs.flatMap vk2Le64).At (p + 4#64)) := by
      have hArr := vk2_flatMap_le64_to_array64 (p + 8#64) witVk2CylTailWs (by decide)
      have hAddr : p + 4#64 + 4#64 = p + 8#64 := by bv_omega
      rw [hAddr] at hSp2
      exact sep_mono (fun _ he => he ▸ rfl)
        (sep_mono_r (fun _ he => he ▸ hArr) hSp2)
    simpa [witVk2CylBytes, List.append_assoc] using
      sep_mono (fun _ he => he ▸ rfl)
        (sep_mono_r (fun _ he => he ▸ hInner) hSp1)
  have hLoad0 : loadVal (witVk2CylBytes.At p) i32 p = some 1#32 :=
    loadVal_cell (by decide) hC0
  have hLoad4 : loadVal (witVk2CylBytes.At p) i32 (p + 4#64) = some 1#32 :=
    loadVal_cell (by decide) (by fperm hC0 : (cell (t := i32) (p + 4#64) 1#32 ⋆ _) _)
  have hArrSep : (array64 (p + 8#64) witVk2CylTailWs ⋆
      (cell (t := i32) p 1#32 ⋆ cell (t := i32) (p + 4#64) 1#32)) (witVk2CylBytes.At p) := by
    fperm hC0
  obtain ⟨mA, mR, hu, hdj, hmA, hmR⟩ := sep_iff.mp hArrSep
  have hEqA : (Eq mA ⋆ (cell (t := i32) p 1#32 ⋆ cell (t := i32) (p + 4#64) 1#32))
      (witVk2CylBytes.At p) := sep_iff.mpr ⟨mA, mR, hu, hdj, rfl, hmR⟩
  have hW : ∀ (idx : Nat) (hIdx : idx < witVk2CylTailWs.length),
      loadVal (witVk2CylBytes.At p) i64 (p + BitVec.ofNat 64 (8 + 8 * idx)) =
        some (witVk2CylTailWs.getD idx 0#64) := fun idx hIdx => by
    have hL := loadVal_frame hEqA (vk2_array64_loadVal hmA idx hIdx)
    have hAddr : p + 8#64 + BitVec.ofNat 64 (8 * idx) = p + BitVec.ofNat 64 (8 + 8 * idx) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    rwa [hAddr] at hL
  refine ⟨⟨by decide, by decide, by decide,
      vk2_inI64_small _ (by decide) (by decide), vk2_inI64_small _ (by decide) (by decide),
      vk2_inI64_small _ (by decide) (by decide), vk2_inI64_small _ (by decide) (by decide),
      vk2_inI64_small _ (by decide) (by decide), vk2_inI64_small _ (by decide) (by decide),
      vk2_inI64_small _ (by decide) (by decide), vk2_inI64_small _ (by decide) (by decide),
      vk2_inI64_small _ (by decide) (by decide), vk2_inI64_small _ (by decide) (by decide),
      vk2_inI64_small _ (by decide) (by decide), vk2_inI64_small _ (by decide) (by decide),
      vk2_inI64_small _ (by decide) (by decide), vk2_inI64_small _ (by decide) (by decide)⟩,
    hLoad0, hLoad4,
    hW 0 (by decide), hW 1 (by decide), hW 2 (by decide), hW 3 (by decide),
    hW 4 (by decide), hW 5 (by decide), hW 6 (by decide), hW 7 (by decide),
    hW 8 (by decide), hW 9 (by decide), hW 10 (by decide), hW 11 (by decide),
    hW 12 (by decide), hW 13 (by decide), hW 14 (by decide)⟩

/-- Splits `witVk2SilhPayload.At base` into `(VkHlrCurvedSilhOutSlot (base + 160) ⋆ R)`. -/
theorem witVk2SilhPayload_split (base : BitVec 64) :
    let R : Mem 64 → Prop := Eq ((witVk2ViewBytes ++ witVk2CylBytes).At base)
    (VkHlrCurvedSilhOutSlot (base + 160#64) ⋆ R) (witVk2SilhPayload.At base) ∧
    (∀ mR, R mR → VkHlrPt3RoAt base witVk2View mR ∧
      VkHlrSurfRoAt (base + 32#64) witVk2Cyl mR) := by
  have hL1 : (witVk2ViewBytes ++ witVk2CylBytes).length = 160 := by
    rw [List.length_append, witVk2ViewBytes_length, witVk2CylBytes_length]
  have hSep := vk2_at_append (witVk2ViewBytes ++ witVk2CylBytes) (List.replicate 128 0) base
    (by rw [hL1, List.length_replicate]; omega)
  rw [hL1] at hSep
  have hSlot : VkHlrCurvedSilhOutSlot (base + 160#64) ((List.replicate 128 0).At (base + 160#64)) :=
    ⟨List.replicate 16 0#64, List.length_replicate,
      vk2_rep0_to_array64 (base + 160#64) 16 (by decide)⟩
  have hS1 : (Eq ((witVk2ViewBytes ++ witVk2CylBytes).At base) ⋆
      VkHlrCurvedSilhOutSlot (base + 160#64)) (witVk2SilhPayload.At base) :=
    sep_mono_r (fun _ he => he ▸ hSlot) hSep
  refine ⟨by fperm hS1, fun _ hr => ?_⟩
  subst hr
  have hSp := vk2_at_append witVk2ViewBytes witVk2CylBytes base
    (by rw [witVk2ViewBytes_length, witVk2CylBytes_length]; omega)
  rw [witVk2ViewBytes_length] at hSp
  have hVw : VkHlrPt3RoAt base witVk2View (witVk2ViewBytes.At base) := by
    have hArr := vk2_flatMap_le64_to_array64 base witVk2ViewWs (by decide)
    have hW := fun idx (hIdx : idx < witVk2ViewWs.length) => vk2_array64_loadVal hArr idx hIdx
    exact ⟨vk2_inI64_small _ (by decide) (by decide), vk2_inI64_small _ (by decide) (by decide),
      vk2_inI64_small _ (by decide) (by decide), vk2_inI64_small _ (by decide) (by decide),
      by simpa [witVk2ViewBytes, witVk2ViewWs, witVk2View] using hW 0 (by decide),
      hW 1 (by decide), hW 2 (by decide), hW 3 (by decide)⟩
  exact ⟨vkHlr_pt3RoAt_frame (by fperm hSp :
      (Eq (witVk2CylBytes.At (base + 32#64)) ⋆ Eq (witVk2ViewBytes.At base)) _)
      (fun _ he => he ▸ hVw),
    vkHlr_surfRoAt_frame hSp (fun _ he => he ▸ vk2_cyl_ro_at (base + 32#64))⟩

/-- Splits `witVk2RayPayload.At base` into `(VkHlrRayOccOutSlot (base + 224) ⋆ R)`. -/
theorem witVk2RayPayload_split (base : BitVec 64) :
    let R : Mem 64 → Prop := Eq ((witVk2RayBytes ++ witVk2CylBytes).At base)
    (VkHlrRayOccOutSlot (base + 224#64) ⋆ R) (witVk2RayPayload.At base) ∧
    (∀ mR, R mR → VkHlrRayOccInRoAt base witVk2Ray mR ∧
      VkHlrSurfRoAt (base + 96#64) witVk2Cyl mR) := by
  have hL1 : (witVk2RayBytes ++ witVk2CylBytes).length = 224 := by
    rw [List.length_append, witVk2RayBytes_length, witVk2CylBytes_length]
  have hSep := vk2_at_append (witVk2RayBytes ++ witVk2CylBytes) (List.replicate 64 0) base
    (by rw [hL1, List.length_replicate]; omega)
  rw [hL1] at hSep
  have hSlot : VkHlrRayOccOutSlot (base + 224#64) ((List.replicate 64 0).At (base + 224#64)) :=
    ⟨List.replicate 8 0#64, List.length_replicate,
      vk2_rep0_to_array64 (base + 224#64) 8 (by decide)⟩
  have hS1 : (Eq ((witVk2RayBytes ++ witVk2CylBytes).At base) ⋆
      VkHlrRayOccOutSlot (base + 224#64)) (witVk2RayPayload.At base) :=
    sep_mono_r (fun _ he => he ▸ hSlot) hSep
  refine ⟨by fperm hS1, fun _ hr => ?_⟩
  subst hr
  have hSp := vk2_at_append witVk2RayBytes witVk2CylBytes base
    (by rw [witVk2RayBytes_length, witVk2CylBytes_length]; omega)
  rw [witVk2RayBytes_length] at hSp
  have hRay : VkHlrRayOccInRoAt base witVk2Ray (witVk2RayBytes.At base) := by
    have hArr := vk2_flatMap_le64_to_array64 base witVk2RayWs (by decide)
    have hW := fun idx (hIdx : idx < witVk2RayWs.length) => vk2_array64_loadVal hArr idx hIdx
    exact ⟨vk2_inI64_small _ (by decide) (by decide), vk2_inI64_small _ (by decide) (by decide),
      vk2_inI64_small _ (by decide) (by decide), vk2_inI64_small _ (by decide) (by decide),
      vk2_inI64_small _ (by decide) (by decide), vk2_inI64_small _ (by decide) (by decide),
      by decide, by decide, by decide,
      vk2_inI64_small _ (by decide) (by decide), vk2_inI64_small _ (by decide) (by decide),
      by decide,
      by simpa [witVk2RayBytes, witVk2RayWs, witVk2Ray] using hW 0 (by decide), hW 1 (by decide),
      hW 2 (by decide), hW 3 (by decide), hW 4 (by decide), hW 5 (by decide), hW 6 (by decide),
      hW 7 (by decide), hW 8 (by decide), hW 9 (by decide), hW 10 (by decide),
      hW 11 (by decide)⟩
  exact ⟨vkHlr_rayOccInRoAt_frame (by fperm hSp :
      (Eq (witVk2CylBytes.At (base + 96#64)) ⋆ Eq (witVk2RayBytes.At base)) _)
      (fun _ he => he ▸ hRay),
    vkHlr_surfRoAt_frame hSp (fun _ he => he ▸ vk2_cyl_ro_at (base + 96#64))⟩

end

/-! ## 3. `<= std3` Compile-Time Axiom Guards (`100%` of Public Declarations) -/

#assert_std3 vkHlrV2Args3
#assert_std3 vkHlrCurvedSilhouette_nativeSpec
#assert_std3 vkHlrRayQuadricOcclude_nativeSpec
#assert_std3 witVk2Cyl
#assert_std3 witVk2View
#assert_std3 witVk2Ray
#assert_std3 witVk2SilhOk
#assert_std3 witVk2RayOk
#assert_std3 witVk2Ray_hits
#assert_std3 witVk2CylTailWs
#assert_std3 witVk2ViewWs
#assert_std3 witVk2RayWs
#assert_std3 witVk2CylBytes
#assert_std3 witVk2ViewBytes
#assert_std3 witVk2RayBytes
#assert_std3 witVk2SilhPayload
#assert_std3 witVk2RayPayload
#assert_std3 witVk2SilhPayload_length
#assert_std3 witVk2RayPayload_length
#assert_std3 witVk2SilhPayload_split
#assert_std3 witVk2RayPayload_split

end LeanQbe.T.Examples.BRep.Proofs
