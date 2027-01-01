/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceUnit
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceChainMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceCoreWp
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
# Arch-Free `QbeCallSpec`, `NativeSpec`, & Curved SSI Witnesses (`NativeBRepVKernelSsiTrace`)
  (`BRep/Proofs/VKernelSsiTraceCallSpecs.lean`)

Provides arch-free contracts lifted by both `Amd64` and `Arm64`
`NativeBRepVKernelSsiTraceSoundness` (`<= std3`, `0 sorry`, `100% #assert_std3`):
1. `vkstEvalSurfGradQ_nativeSpec` (`brep_vkst_eval_surf_grad_q`)
2. `vkstSsiTangentQ_nativeSpec` (`brep_vkst_ssi_tangent_q`)
3. `vkstNewtonProjectStep_nativeSpec` (`brep_vkst_newton_project_step`)
4. `vkstMarchSsiSegment_nativeSpec` (`brep_vkst_march_ssi_segment`)
5. `vkstDetectBranchAndSplit_nativeSpec` (`brep_vkst_detect_branch_and_split`)
6. `vkstFitHermiteBezierSeg_nativeSpec` (`brep_vkst_fit_hermite_bezier_seg`)
7. `witVkstEllipseTangentPayload` (`592` B) & `witVkstEllipseTangent_nativeSpec_ok`:
   Plane `3y+4z=0` ∩ Cylinder `x^2+y^2=25` at `(5,0,0)` returning `rc = 1#64`, `status = 1`,
   `T = (0, 40, -30)`, `||T||^2 = 2500`.
8. `witVkstSteinmetzMarchPayload` (`1504` B) & `witVkstSteinmetzMarch_nativeSpec_ok`:
   Steinmetz `CylX(R=10) ∩ CylZ(R=10)` 4-step certified SSI march returning `rc = 1#64`,
   `nPts = 5`, `stopReason = 4` (`STOP_MAX_STEPS`), all 5 samples certified on both cylinders.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Native
open LeanQbe.T.Exec
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

@[expose] public section

def vkstEvalSurfGradQNativeArgs : List NativeArg := [.imm 0, .imm 0, .imm 0]
def vkstSsiTangentQNativeArgs : List NativeArg := [.imm 0, .imm 0, .imm 0, .imm 0]
def vkstNewtonProjectStepNativeArgs : List NativeArg := [.imm 0, .imm 0, .imm 0, .imm 0, .imm 0]
def vkstMarchSsiSegmentNativeArgs : List NativeArg := [.imm 0, .imm 0, .imm 0, .imm 0, .imm 0]
def vkstDetectBranchAndSplitNativeArgs : List NativeArg := [.imm 0, .imm 0, .imm 0, .imm 0, .imm 0]
def vkstFitHermiteBezierSegNativeArgs : List NativeArg := [.imm 0, .imm 0]

/-- Exact 8-byte little-endian encoding of a 64-bit word. -/
def vkstEncU64 (v : BitVec 64) : List UInt8 := Int.toBytes 8 v.toInt

/-- Exact 4-byte little-endian encoding of a 32-bit word. -/
def vkstEncU32 (v : BitVec 32) : List UInt8 := Int.toBytes 4 v.toInt

/-- 15 `u64`/`i64` tail words (`120` B) of `BrepVkabSurf` after `{surf_id, kind}`. -/
def vkstSurfTailWords (s : VkabSurfModel) : List (BitVec 64) :=
  [ BitVec.ofNat 64 s.frameScale
  , BitVec.ofInt 64 s.cx, BitVec.ofInt 64 s.cy, BitVec.ofInt 64 s.cz
  , BitVec.ofInt 64 s.ux, BitVec.ofInt 64 s.uy, BitVec.ofInt 64 s.uz
  , BitVec.ofInt 64 s.vx, BitVec.ofInt 64 s.vy, BitVec.ofInt 64 s.vz
  , BitVec.ofInt 64 s.wx, BitVec.ofInt 64 s.wy, BitVec.ofInt 64 s.wz
  , BitVec.ofInt 64 s.r1, BitVec.ofInt 64 s.r2 ]

/-- Exact 128-byte LP64 encoding of `BrepVkabSurf`. -/
def vkstEncSurf (s : VkabSurfModel) : List UInt8 :=
  vkstEncU32 (BitVec.ofNat 32 s.surfId) ++ vkstEncU32 (BitVec.ofNat 32 s.kind) ++
    (vkstSurfTailWords s).flatMap vkstEncU64

/-- 4 `i64`/`u64` words (`32` B) encoding `BrepVkstRatPt3`. -/
def vkstRatPt3Words (pt : VkstRatPt3Model) : List (BitVec 64) :=
  [BitVec.ofInt 64 pt.xQ, BitVec.ofInt 64 pt.yQ, BitVec.ofInt 64 pt.zQ, BitVec.ofNat 64 pt.q]

/-- Exact 32-byte LP64 encoding of `BrepVkstRatPt3`. -/
def vkstEncRatPt3 (pt : VkstRatPt3Model) : List UInt8 :=
  (vkstRatPt3Words pt).flatMap vkstEncU64

/-- 22 `i64`/`u64` words (`176` B) encoding `BrepVkstMarchCfg`. -/
def vkstMarchCfgWords (c : VkstMarchCfgModel) : List (BitVec 64) :=
  vkstRatPt3Words c.pStart ++
  [ BitVec.ofInt 64 c.dirSgn, BitVec.ofNat 64 c.hNum, BitVec.ofNat 64 c.hDen
  , BitVec.ofInt 64 c.xmin, BitVec.ofInt 64 c.ymin, BitVec.ofInt 64 c.zmin
  , BitVec.ofInt 64 c.xmax, BitVec.ofInt 64 c.ymax, BitVec.ofInt 64 c.zmax
  , BitVec.ofNat 64 c.maxSteps, BitVec.ofNat 64 c.stepMaxSq, BitVec.ofNat 64 c.closeTolSq
  , BitVec.ofNat 64 c.tolANum, BitVec.ofNat 64 c.tolADen
  , BitVec.ofNat 64 c.tolBNum, BitVec.ofNat 64 c.tolBDen
  , BitVec.ofNat 64 c.newtonIters, BitVec.ofNat 64 c.outCap ]

/-- Exact 176-byte LP64 encoding of `BrepVkstMarchCfg`. -/
def vkstEncMarchCfg (c : VkstMarchCfgModel) : List UInt8 :=
  (vkstMarchCfgWords c).flatMap vkstEncU64

/-- Position-independent 592-byte payload for Plane∩Cylinder ellipse tangent witness:
`[0..128)` `witVkstTiltPlane`, `[128..256)` `witVkstCylZ5`, `[256..288)` `witVkstEllPt`,
`[288..592)` zeroed 304-byte `BrepVkstTangentOut`. -/
def witVkstEllipseTangentPayload : List UInt8 :=
  vkstEncSurf witVkstTiltPlane ++ vkstEncSurf witVkstCylZ5 ++ vkstEncRatPt3 witVkstEllPt ++
    (List.replicate 38 (0#64)).flatMap vkstEncU64

/-- Position-independent 1504-byte payload for Steinmetz `CylX10 ∩ CylZ10` SSI march witness:
`[0..128)` `witVkstCylX10`, `[128..256)` `witVkstCylZ10`, `[256..432)` `witVkstSteinmetzCfg`,
`[432..688)` zeroed 256-byte `out_pts[8]`, `[688..1504)` zeroed 816-byte `BrepVkstMarchOut`. -/
def witVkstSteinmetzMarchPayload : List UInt8 :=
  vkstEncSurf witVkstCylX10 ++ vkstEncSurf witVkstCylZ10 ++
    vkstEncMarchCfg witVkstSteinmetzCfg ++
    (List.replicate 32 (0#64)).flatMap vkstEncU64 ++
    (List.replicate 102 (0#64)).flatMap vkstEncU64

end

/-! ## 1. Internal Byte-Slice & Env Helpers -/

private theorem vkst_specs_nodup : (vkstSpecs.map SpecEntry.name).Nodup := by
  have h1 : vkstSpecs.map SpecEntry.name = brepVKernelSsiTraceMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepVKernelSsiTraceSpecs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]; exact (List.nodup_append.mp brepVKernelSsiTraceMod_ok.nodup).1

private theorem vkst_env_has {e : SpecEntry} (hmem : e ∈ vkstSpecs)
    (hnoex : e.noExit = false) : brepVKernelSsiTraceEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self vkst_specs_nodup).has_of_noExit_false hmem hnoex

private theorem vkst_fn_wp {f : Fn} (hf : f ∈ brepVKernelSsiTraceMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : brepVKernelSsiTraceEnv f.name f.as f.rs xs m Q X) :
    Func.wp brepVKernelSsiTraceEnv f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (brepVKernelSsiTraceMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

private theorem vkst_encU64_len (v : BitVec 64) : (vkstEncU64 v).length = 8 := by
  simp [vkstEncU64, Int.toBytes_length]

private theorem vkst_encU32_len (v : BitVec 32) : (vkstEncU32 v).length = 4 := by
  simp [vkstEncU32, Int.toBytes_length]

private theorem vkst_flatMap_encU64_len (ws : List (BitVec 64)) :
    (ws.flatMap vkstEncU64).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.flatMap_cons, List.length_append, vkst_encU64_len, ih, List.length_cons]
    omega

private theorem vkst_encU64_list_at (ptr : BitVec 64) (ws : List (BitVec 64))
    (hLen : 8 * ws.length ≤ 2 ^ 64) :
    Eq ((ws.flatMap vkstEncU64).At ptr) = array64 ptr ws := by
  induction ws generalizing ptr with
  | nil =>
    funext m; apply propext
    rw [array64_nil, emp_iff, List.flatMap_nil, list_At_nil_eq_empty]; exact eq_comm
  | cons w rest ih =>
    simp only [List.flatMap_cons, array64]
    have hL : (vkstEncU64 w).length + (rest.flatMap vkstEncU64).length ≤ 2 ^ 64 := by
      rw [vkst_encU64_len, vkst_flatMap_encU64_len]; simp at hLen; omega
    rw [Mem.At_append_sep (vkstEncU64 w) (rest.flatMap vkstEncU64) ptr hL, vkst_encU64_len,
      show Eq ((vkstEncU64 w).At ptr) = cell64 ptr w from rfl,
      show ptr + BitVec.ofNat 64 8 = ptr + 8#64 from rfl,
      ih (ptr + 8#64) (by simp at hLen; omega)]
    rfl

private theorem vkst_array64_load_i {ptr : BitVec 64} {ws : List (BitVec 64)} {i : Nat}
    (hi : i < ws.length) {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 ptr ws ⋆ R) m) :
    loadVal m i64 (ptr + BitVec.ofNat 64 (8 * i)) = some (ws[i]'hi) := by
  induction ws generalizing ptr i R m with
  | nil => simp at hi
  | cons w rest ih =>
    simp only [array64] at hm
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      exact loadVal_cell64 (fperm% hm : (cell64 ptr w ⋆ _) m)
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      have hA : ptr + 8#64 + BitVec.ofNat 64 (8 * j) = ptr + BitVec.ofNat 64 (8 * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      simpa [hA] using ih hj (fperm% hm : (array64 (ptr + 8#64) rest ⋆ _) m)

private theorem vkst_array64_to_word64Slots {ptr : BitVec 64} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 ptr ws ⋆ R) m) :
    (VkstWord64Slots ptr ws.length ⋆ R) m := by
  induction ws generalizing ptr R m with
  | nil => simpa [array64, VkstWord64Slots] using hm
  | cons w rest ih =>
    simp only [array64, List.length_cons, VkstWord64Slots] at hm ⊢
    obtain ⟨m1, m2, hu, hdj, hC, hRest⟩ :=
      sep_iff.mp (fperm% hm : (cell64 ptr w ⋆ (array64 (ptr + 8#64) rest ⋆ R)) m)
    have hSub := ih (ptr := ptr + 8#64) (R := R) hRest
    have hEx : ((fun mx => ∃ v : BitVec 64, cell64 ptr v mx) ⋆
        (VkstWord64Slots (ptr + 8#64) rest.length ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨w, hC⟩, hSub⟩
    fperm hEx

private theorem vkst_word64Slots_to_ratPt3Slots {ptr : BitVec 64} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkstWord64Slots ptr (4 * n) ⋆ R) m) :
    (VkstRatPt3Slots ptr n ⋆ R) m := by
  induction n generalizing ptr R m with
  | zero => simpa [VkstWord64Slots, VkstRatPt3Slots] using hm
  | succ k ih =>
    have hEq : 4 * (k + 1) = 4 + 4 * k := by omega
    rw [hEq, vkst_word64Slots_append] at hm
    simp only [VkstRatPt3Slots]
    have hSub := ih (ptr := ptr + 32#64) (R := VkstWord64Slots ptr 4 ⋆ R) (by fperm hm)
    fperm hSub

private theorem vkst_encSurf_len (s : VkabSurfModel) : (vkstEncSurf s).length = 128 := by
  simp only [vkstEncSurf, List.length_append, vkst_encU32_len, vkst_flatMap_encU64_len,
    vkstSurfTailWords, List.length_cons, List.length_nil]

private theorem vkst_encRatPt3_len (pt : VkstRatPt3Model) : (vkstEncRatPt3 pt).length = 32 := by
  simp only [vkstEncRatPt3, vkst_flatMap_encU64_len, vkstRatPt3Words,
    List.length_cons, List.length_nil]

private theorem vkst_encMarchCfg_len (c : VkstMarchCfgModel) : (vkstEncMarchCfg c).length = 176 :=
  by
  simp only [vkstEncMarchCfg, vkst_flatMap_encU64_len, vkstMarchCfgWords, vkstRatPt3Words,
    List.length_append, List.length_cons, List.length_nil]

private theorem vkst_encSurf_roAt {ptr : BitVec 64} {s : VkabSurfModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hRep : VkstSurfInRange s)
    (hm : (Eq ((vkstEncSurf s).At ptr) ⋆ R) m) : VkstSurfRoAt ptr s m := by
  unfold vkstEncSurf at hm
  have hL1 : (vkstEncU32 (BitVec.ofNat 32 s.surfId) ++ vkstEncU32 (BitVec.ofNat 32 s.kind)).length +
      ((vkstSurfTailWords s).flatMap vkstEncU64).length ≤ 2 ^ 64 := by
    simp only [List.length_append, vkst_encU32_len, vkst_flatMap_encU64_len, vkstSurfTailWords,
      List.length_cons, List.length_nil]
    decide
  have hL2 : (vkstEncU32 (BitVec.ofNat 32 s.surfId)).length +
      (vkstEncU32 (BitVec.ofNat 32 s.kind)).length ≤ 2 ^ 64 := by
    simp [vkst_encU32_len]
  rw [Mem.At_append_sep _ _ ptr hL1, Mem.At_append_sep _ _ ptr hL2] at hm
  simp only [List.length_append, vkst_encU32_len] at hm
  rw [vkst_encU64_list_at (ptr + 8#64) (vkstSurfTailWords s) (by simp [vkstSurfTailWords]),
    show Eq ((vkstEncU32 (BitVec.ofNat 32 s.surfId)).At ptr) =
      cell (t := i32) ptr (BitVec.ofNat 32 s.surfId) from rfl,
    show Eq ((vkstEncU32 (BitVec.ofNat 32 s.kind)).At (ptr + 4#64)) =
      cell (t := i32) (ptr + 4#64) (BitVec.ofNat 32 s.kind) from rfl] at hm
  have hId : loadVal m i32 ptr = some (BitVec.ofNat 32 s.surfId) :=
    loadVal_cell (t := i32) (by decide) (fperm% hm : (cell (t := i32) ptr _ ⋆ _) m)
  have hKind : loadVal m i32 (ptr + 4#64) = some (BitVec.ofNat 32 s.kind) :=
    loadVal_cell (t := i32) (by decide) (fperm% hm : (cell (t := i32) (ptr + 4#64) _ ⋆ _) m)
  have hLd := fun (i : Nat) (hi : i < (vkstSurfTailWords s).length) =>
    vkst_array64_load_i hi (fperm% hm : (array64 (ptr + 8#64) (vkstSurfTailWords s) ⋆ _) m)
  have hA : ∀ a b : BitVec 64, ptr + a + b = ptr + (a + b) := fun a b => BitVec.add_assoc ..
  refine ⟨hRep, hId, hKind,
    by simpa [hA, vkstSurfTailWords] using hLd 0 (by simp [vkstSurfTailWords]),
    by simpa [hA, vkstSurfTailWords] using hLd 1 (by simp [vkstSurfTailWords]),
    by simpa [hA, vkstSurfTailWords] using hLd 2 (by simp [vkstSurfTailWords]),
    by simpa [hA, vkstSurfTailWords] using hLd 3 (by simp [vkstSurfTailWords]),
    by simpa [hA, vkstSurfTailWords] using hLd 4 (by simp [vkstSurfTailWords]),
    by simpa [hA, vkstSurfTailWords] using hLd 5 (by simp [vkstSurfTailWords]),
    by simpa [hA, vkstSurfTailWords] using hLd 6 (by simp [vkstSurfTailWords]),
    by simpa [hA, vkstSurfTailWords] using hLd 7 (by simp [vkstSurfTailWords]),
    by simpa [hA, vkstSurfTailWords] using hLd 8 (by simp [vkstSurfTailWords]),
    by simpa [hA, vkstSurfTailWords] using hLd 9 (by simp [vkstSurfTailWords]),
    by simpa [hA, vkstSurfTailWords] using hLd 10 (by simp [vkstSurfTailWords]),
    by simpa [hA, vkstSurfTailWords] using hLd 11 (by simp [vkstSurfTailWords]),
    by simpa [hA, vkstSurfTailWords] using hLd 12 (by simp [vkstSurfTailWords]),
    by simpa [hA, vkstSurfTailWords] using hLd 13 (by simp [vkstSurfTailWords]),
    by simpa [hA, vkstSurfTailWords] using hLd 14 (by simp [vkstSurfTailWords])⟩

private theorem vkst_encRatPt3_roAt {ptr : BitVec 64} {pt : VkstRatPt3Model}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hB : vkstInI64 pt.xQ ∧ vkstInI64 pt.yQ ∧ vkstInI64 pt.zQ ∧ pt.q < 2 ^ 64)
    (hm : (Eq ((vkstEncRatPt3 pt).At ptr) ⋆ R) m) : VkstRatPt3RoAt ptr pt m := by
  rw [vkstEncRatPt3, vkst_encU64_list_at ptr (vkstRatPt3Words pt) (by simp [vkstRatPt3Words])] at hm
  have hLd := fun (i : Nat) (hi : i < (vkstRatPt3Words pt).length) => vkst_array64_load_i hi hm
  exact ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2,
    by simpa [vkstRatPt3Words] using hLd 0 (by simp [vkstRatPt3Words]),
    by simpa [vkstRatPt3Words] using hLd 1 (by simp [vkstRatPt3Words]),
    by simpa [vkstRatPt3Words] using hLd 2 (by simp [vkstRatPt3Words]),
    by simpa [vkstRatPt3Words] using hLd 3 (by simp [vkstRatPt3Words])⟩

private theorem vkst_encMarchCfg_roAt {ptr : BitVec 64} {c : VkstMarchCfgModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hB : vkstInI64 c.pStart.xQ ∧ vkstInI64 c.pStart.yQ ∧ vkstInI64 c.pStart.zQ ∧
      c.pStart.q < 2 ^ 64 ∧ vkstInI64 c.dirSgn ∧ c.hNum < 2 ^ 64 ∧ c.hDen < 2 ^ 64 ∧
      vkstInI64 c.xmin ∧ vkstInI64 c.ymin ∧ vkstInI64 c.zmin ∧
      vkstInI64 c.xmax ∧ vkstInI64 c.ymax ∧ vkstInI64 c.zmax ∧
      c.maxSteps < 2 ^ 64 ∧ c.stepMaxSq < 2 ^ 64 ∧ c.closeTolSq < 2 ^ 64 ∧
      c.tolANum < 2 ^ 64 ∧ c.tolADen < 2 ^ 64 ∧ c.tolBNum < 2 ^ 64 ∧ c.tolBDen < 2 ^ 64 ∧
      c.newtonIters < 2 ^ 64 ∧ c.outCap < 2 ^ 64)
    (hm : (Eq ((vkstEncMarchCfg c).At ptr) ⋆ R) m) : VkstMarchCfgRoAt ptr c m := by
  rw [vkstEncMarchCfg,
    vkst_encU64_list_at ptr (vkstMarchCfgWords c) (by simp [vkstMarchCfgWords,
      vkstRatPt3Words])] at hm
  have hLd := fun (i : Nat) (hi : i < (vkstMarchCfgWords c).length) => vkst_array64_load_i hi hm
  refine ⟨hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1,
      by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 0 (by simp [vkstMarchCfgWords,
        vkstRatPt3Words]),
      by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 1 (by simp [vkstMarchCfgWords,
        vkstRatPt3Words]),
      by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 2 (by simp [vkstMarchCfgWords,
        vkstRatPt3Words]),
      by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 3 (by simp [vkstMarchCfgWords,
        vkstRatPt3Words])⟩,
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 4 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 5 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 6 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 7 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 8 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 9 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 10 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 11 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 12 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 13 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 14 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 15 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 16 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 17 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 18 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 19 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 20 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words]),
    by simpa [vkstMarchCfgWords, vkstRatPt3Words] using hLd 21 (by simp [vkstMarchCfgWords,
      vkstRatPt3Words])⟩

/-! ## 2. Arch-Free `NativeSpec` Contracts for All 6 Exports -/

public section

/-- 1. Full pointer-graph `NativeSpec` for `brep_vkst_eval_surf_grad_q`. -/
theorem vkstEvalSurfGradQ_nativeSpec
    {pSurf pPt pOut : BitVec 64} {s : VkabSurfModel} {pt : VkstRatPt3Model}
    {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hNe : pSurf ≠ 0#64 ∧ pPt ≠ 0#64 ∧ pOut ≠ 0#64)
    (hRmR : R mR) (hSRo : VkstSurfRoAt pSurf s mR) (hPtRo : VkstRatPt3RoAt pPt pt mR)
    (hMem : (VkstWord64Slots pOut 12 ⋆ Eq mR) m) :
    brepVKernelSsiTraceUnit.nativeSpec "brep_vkst_eval_surf_grad_q"
      vkstEvalSurfGradQNativeArgs (pSurf, pPt, pOut, ()) m
      (fun rets m' =>
        (VkstSurfEvalQValid s pt →
          rets.1 = 1#64 ∧ (VkstSurfGradOutAt pOut (vkstEvalSurfGradOut s pt) ⋆ R) m') ∧
        (¬ VkstSurfEvalQValid s pt →
          rets.1 = BitVec.ofNat 64 vkstErrDegenerate ∧ m' = m)) X := by
  have hHas : brepVKernelSsiTraceEnv.Has "brep_vkst_eval_surf_grad_q" vkstEvalSurfGradQSpec :=
    vkst_env_has (e := ⟨"brep_vkst_eval_surf_grad_q", [i64, i64, i64], [i64],
      vkstEvalSurfGradQSpec, false⟩) (by simp [vkstSpecs]) rfl
  have hMemFn : brep_vkst_eval_surf_grad_q ∈ brepVKernelSsiTraceMod.fns := by
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  refine ⟨brep_vkst_eval_surf_grad_q.body, hMemFn, ?_⟩
  apply vkst_fn_wp hMemFn
  apply hHas (pSurf, pPt, pOut, ()) m _ (fun _ _ _ _ => False)
  dsimp only [vkstEvalSurfGradQSpec]
  have hN : ¬(pSurf = 0#64 ∨ pPt = 0#64 ∨ pOut = 0#64) := by
    rintro (h | h | h); · exact hNe.1 h
    · exact hNe.2.1 h
    · exact hNe.2.2 h
  rw [ite_eq_right hN]
  refine ⟨s, pt, R, mR, hRmR, hSRo, hPtRo, hMem, ?_⟩
  by_cases hV : VkstSurfEvalQValid s pt
  · exact Or.inl ⟨hV, fun m' hm' => ⟨fun _ => ⟨rfl, hm'⟩, fun h => absurd hV h⟩⟩
  · exact Or.inr ⟨hV, ⟨fun h => absurd h hV, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- 2. Full pointer-graph `NativeSpec` for `brep_vkst_ssi_tangent_q`. -/
theorem vkstSsiTangentQ_nativeSpec
    {pSa pSb pPt pOut : BitVec 64} {sa sb : VkabSurfModel} {pt : VkstRatPt3Model}
    {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hNe : pSa ≠ 0#64 ∧ pSb ≠ 0#64 ∧ pPt ≠ 0#64 ∧ pOut ≠ 0#64)
    (hOutNw : pOut.toNat + 304 < 2 ^ 64)
    (hRmR : R mR) (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR)
    (hPtRo : VkstRatPt3RoAt pPt pt mR)
    (hMem : (VkstWord64Slots pOut 38 ⋆ Eq mR) m) :
    brepVKernelSsiTraceUnit.nativeSpec "brep_vkst_ssi_tangent_q"
      vkstSsiTangentQNativeArgs (pSa, pSb, pPt, pOut, ()) m
      (fun rets m' =>
        (VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt →
          let (rc, res) := vkstSsiTangentEval sa sb pt
          rets.1 = BitVec.ofNat 64 rc ∧
          (rc = vkstOk → (VkstTangentOutAt pOut res ⋆ R) m') ∧
          (rc ≠ vkstOk → (VkstWord64Slots pOut 38 ⋆ R) m')) ∧
        (¬ (VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt) →
          rets.1 = BitVec.ofNat 64 vkstErrDegenerate ∧ (VkstWord64Slots pOut 38 ⋆ R) m')) X := by
  have hHas : brepVKernelSsiTraceEnv.Has "brep_vkst_ssi_tangent_q" vkstSsiTangentQSpec :=
    vkst_env_has (e := ⟨"brep_vkst_ssi_tangent_q", [i64, i64, i64, i64], [i64],
      vkstSsiTangentQSpec, false⟩) (by simp [vkstSpecs]) rfl
  have hMemFn : brep_vkst_ssi_tangent_q ∈ brepVKernelSsiTraceMod.fns := by
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  refine ⟨brep_vkst_ssi_tangent_q.body, hMemFn, ?_⟩
  apply vkst_fn_wp hMemFn
  apply hHas (pSa, pSb, pPt, pOut, ()) m _ (fun _ _ _ _ => False)
  dsimp only [vkstSsiTangentQSpec]
  have hN : ¬(pSa = 0#64 ∨ pSb = 0#64 ∨ pPt = 0#64 ∨ pOut = 0#64) := by
    rintro (h | h | h | h); · exact hNe.1 h
    · exact hNe.2.1 h
    · exact hNe.2.2.1 h
    · exact hNe.2.2.2 h
  rw [ite_eq_right hN]
  refine ⟨sa, sb, pt, R, mR, hRmR, hOutNw, hSaRo, hSbRo, hPtRo, hMem, ?_⟩
  by_cases hV : VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt
  · refine Or.inl ⟨hV.1, hV.2, ?_⟩
    split
    · rename_i hOk; intro m' hm'
      exact ⟨fun _ => ⟨by rw [hOk], fun _ => hm', fun h => absurd hOk h⟩, fun h => absurd hV h⟩
    · rename_i hNeOk; intro m' hm'
      exact ⟨fun _ => ⟨rfl, fun h => absurd h hNeOk, fun _ => hm'⟩, fun h => absurd hV h⟩
  · exact Or.inr ⟨hV, fun m' hm' => ⟨fun h => absurd h hV, fun _ => ⟨rfl, hm'⟩⟩⟩

/-- 3. Full pointer-graph `NativeSpec` for `brep_vkst_newton_project_step`. -/
theorem vkstNewtonProjectStep_nativeSpec
    {pSa pSb pP0 pCfg pOut : BitVec 64} {sa sb : VkabSurfModel}
    {p0 : VkstRatPt3Model} {cfg : VkstNewtonCfgModel}
    {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hNe : pSa ≠ 0#64 ∧ pSb ≠ 0#64 ∧ pP0 ≠ 0#64 ∧ pCfg ≠ 0#64 ∧ pOut ≠ 0#64)
    (hOutNw : pOut.toNat + 368 < 2 ^ 64)
    (hRmR : R mR) (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR)
    (hP0Ro : VkstRatPt3RoAt pP0 p0 mR) (hCfgRo : VkstNewtonCfgRoAt pCfg cfg mR)
    (hMem : (VkstWord64Slots pOut 46 ⋆ Eq mR) m) :
    brepVKernelSsiTraceUnit.nativeSpec "brep_vkst_newton_project_step"
      vkstNewtonProjectStepNativeArgs (pSa, pSb, pP0, pCfg, pOut, ()) m
      (fun rets m' =>
        (VkstNewtonCfgValid sa sb cfg →
          let (rc, res) := vkstNewtonProjectEval sa sb p0 cfg
          rets.1 = BitVec.ofNat 64 rc ∧
          (rc = vkstOk → (VkstNewtonOutAt pOut res ⋆ R) m') ∧
          (rc ≠ vkstOk → (VkstWord64Slots pOut 46 ⋆ R) m')) ∧
        (¬ VkstNewtonCfgValid sa sb cfg →
          rets.1 = BitVec.ofNat 64 vkstErrDegenerate ∧ m' = m)) X := by
  have hHas : brepVKernelSsiTraceEnv.Has "brep_vkst_newton_project_step"
      vkstNewtonProjectStepSpec :=
    vkst_env_has (e := ⟨"brep_vkst_newton_project_step", [i64, i64, i64, i64, i64], [i64],
      vkstNewtonProjectStepSpec, false⟩) (by simp [vkstSpecs]) rfl
  have hMemFn : brep_vkst_newton_project_step ∈ brepVKernelSsiTraceMod.fns := by
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  refine ⟨brep_vkst_newton_project_step.body, hMemFn, ?_⟩
  apply vkst_fn_wp hMemFn
  apply hHas (pSa, pSb, pP0, pCfg, pOut, ()) m _ (fun _ _ _ _ => False)
  dsimp only [vkstNewtonProjectStepSpec]
  have hN : ¬(pSa = 0#64 ∨ pSb = 0#64 ∨ pP0 = 0#64 ∨ pCfg = 0#64 ∨ pOut = 0#64) := by
    rintro (h | h | h | h | h); · exact hNe.1 h
    · exact hNe.2.1 h
    · exact hNe.2.2.1 h
    · exact hNe.2.2.2.1 h
    · exact hNe.2.2.2.2 h
  rw [ite_eq_right hN]
  refine ⟨sa, sb, p0, cfg, R, mR, hRmR, hOutNw, hSaRo, hSbRo, hP0Ro, hCfgRo, hMem, ?_⟩
  by_cases hV : VkstNewtonCfgValid sa sb cfg
  · refine Or.inl ⟨hV, ?_⟩
    split
    · rename_i hOk; intro m' hm'
      exact ⟨fun _ => ⟨by rw [hOk], fun _ => hm', fun h => absurd hOk h⟩, fun h => absurd hV h⟩
    · rename_i hNeOk; intro m' hm'
      exact ⟨fun _ => ⟨rfl, fun h => absurd h hNeOk, fun _ => hm'⟩, fun h => absurd hV h⟩
  · exact Or.inr ⟨hV, ⟨fun h => absurd h hV, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- 4. Full pointer-graph `NativeSpec` for `brep_vkst_march_ssi_segment`. -/
theorem vkstMarchSsiSegment_nativeSpec
    {pSa pSb pCfg pPts pInfo : BitVec 64} {sa sb : VkabSurfModel} {cfg : VkstMarchCfgModel}
    {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hNe : pSa ≠ 0#64 ∧ pSb ≠ 0#64 ∧ pCfg ≠ 0#64 ∧ pPts ≠ 0#64 ∧ pInfo ≠ 0#64)
    (hInfoNw : pInfo.toNat + 816 < 2 ^ 64)
    (hPtsNw : pPts.toNat + 32 * cfg.outCap < 2 ^ 64)
    (hCfgNw : pCfg.toNat + 176 < 2 ^ 64)
    (hRmR : R mR) (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR)
    (hCfgRo : VkstMarchCfgRoAt pCfg cfg mR)
    (hMem : (VkstRatPt3Slots pPts cfg.outCap ⋆ VkstWord64Slots pInfo 102 ⋆ Eq mR) m) :
    brepVKernelSsiTraceUnit.nativeSpec "brep_vkst_march_ssi_segment"
      vkstMarchSsiSegmentNativeArgs (pSa, pSb, pCfg, pPts, pInfo, ()) m
      (fun rets m' =>
        (cfg.outCap = 0 → rets.1 = BitVec.ofNat 64 vkstErrCapacity ∧ m' = m) ∧
        (cfg.outCap ≠ 0 → ¬ VkstMarchCfgValid sa sb cfg →
          rets.1 = BitVec.ofNat 64 vkstErrDegenerate ∧ m' = m) ∧
        (cfg.outCap ≠ 0 → VkstMarchCfgValid sa sb cfg → ¬ VkstMarchStartOk sa sb cfg →
          rets.1 = BitVec.ofNat 64 vkstErrCertFail ∧
          (VkstRatPt3Slots pPts cfg.outCap ⋆ VkstWord64Slots pInfo 102 ⋆ R) m') ∧
        (cfg.outCap ≠ 0 → VkstMarchCfgValid sa sb cfg → VkstMarchStartOk sa sb cfg →
          let (rc, pts, info) := vkstMarchSsiEval sa sb cfg
          rets.1 = BitVec.ofNat 64 rc ∧
          (VkstRatPt3ArrayAt pPts pts ⋆
           VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * pts.length)) (cfg.outCap - pts.length) ⋆
           VkstMarchOutAt pInfo info ⋆ R) m')) X := by
  have hHas : brepVKernelSsiTraceEnv.Has "brep_vkst_march_ssi_segment"
      vkstMarchSsiSegmentSpec :=
    vkst_env_has (e := ⟨"brep_vkst_march_ssi_segment", [i64, i64, i64, i64, i64], [i64],
      vkstMarchSsiSegmentSpec, false⟩) (by simp [vkstSpecs]) rfl
  have hMemFn : brep_vkst_march_ssi_segment ∈ brepVKernelSsiTraceMod.fns := by
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  refine ⟨brep_vkst_march_ssi_segment.body, hMemFn, ?_⟩
  apply vkst_fn_wp hMemFn
  apply hHas (pSa, pSb, pCfg, pPts, pInfo, ()) m _ (fun _ _ _ _ => False)
  dsimp only [vkstMarchSsiSegmentSpec]
  have hN : ¬(pSa = 0#64 ∨ pSb = 0#64 ∨ pCfg = 0#64 ∨ pPts = 0#64 ∨ pInfo = 0#64) := by
    rintro (h | h | h | h | h); · exact hNe.1 h
    · exact hNe.2.1 h
    · exact hNe.2.2.1 h
    · exact hNe.2.2.2.1 h
    · exact hNe.2.2.2.2 h
  rw [ite_eq_right hN]
  refine ⟨sa, sb, cfg, R, mR, hRmR, hInfoNw, hPtsNw, hCfgNw, hSaRo, hSbRo, hCfgRo, hMem, ?_⟩
  by_cases hCap0 : cfg.outCap = 0
  · rw [ite_eq_left hCap0]
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun h _ => absurd hCap0 h, fun h _ _ => absurd hCap0 h,
      fun h _ _ => absurd hCap0 h⟩
  · rw [ite_eq_right hCap0]
    by_cases hCfgV : VkstMarchCfgValid sa sb cfg
    · by_cases hSt : VkstMarchStartOk sa sb cfg
      · refine Or.inr (Or.inr ⟨hCfgV, hSt, fun m' hm' => ?_⟩)
        exact ⟨fun h => absurd h hCap0, fun _ h => absurd hCfgV h,
          fun _ _ h => absurd hSt h, fun _ _ _ => ⟨rfl, hm'⟩⟩
      · refine Or.inr (Or.inl ⟨hCfgV, hSt, fun m' hm' => ?_⟩)
        exact ⟨fun h => absurd h hCap0, fun _ h => absurd hCfgV h,
          fun _ _ _ => ⟨rfl, hm'⟩, fun _ _ h => absurd h hSt⟩
    · refine Or.inl ⟨hCfgV, ?_⟩
      exact ⟨fun h => absurd h hCap0, fun _ _ => ⟨rfl, rfl⟩,
        fun _ h _ => absurd h hCfgV, fun _ h _ => absurd h hCfgV⟩

/-- 5. Full pointer-graph `NativeSpec` for `brep_vkst_detect_branch_and_split`. -/
theorem vkstDetectBranchAndSplit_nativeSpec
    {pSa pSb pInp pSplits pInfo ptsPtr plPtr : BitVec 64}
    {sa sb : VkabSurfModel} {nPts nPlanes outCap pad : Nat}
    {pts : List VkstRatPt3Model} {planes : List VkstPlaneModel}
    {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hNe : pSa ≠ 0#64 ∧ pSb ≠ 0#64 ∧ pInp ≠ 0#64 ∧ pSplits ≠ 0#64 ∧ pInfo ≠ 0#64)
    (hInfoNw : pInfo.toNat + 320 < 2 ^ 64)
    (hRmR : R mR) (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR)
    (hInpRo : VkstSplitInRoAt pInp ptsPtr nPts plPtr nPlanes outCap pad mR)
    (hPtsArr : ptsPtr ≠ 0#64 ∧ 2 ≤ nPts ∧ nPts ≤ vkstMaxChain →
      ptsPtr.toNat + 32 * nPts < 2 ^ 64 ∧ pts.length = nPts ∧ VkstRatPt3RoArrayAt ptsPtr pts mR)
    (hPlArr : 0 < nPlanes ∧ nPlanes ≤ vkstMaxPlanes ∧ plPtr ≠ 0#64 →
      planes.length = nPlanes ∧ VkstPlaneRoArrayAt plPtr planes mR)
    (hPlZero : nPlanes = 0 → planes = [])
    (hMem : (VkstSplitEvtSlots pSplits outCap ⋆ VkstWord64Slots pInfo 40 ⋆ Eq mR) m) :
    brepVKernelSsiTraceUnit.nativeSpec "brep_vkst_detect_branch_and_split"
      vkstDetectBranchAndSplitNativeArgs (pSa, pSb, pInp, pSplits, pInfo, ()) m
      (fun rets m' =>
        let inputsValid : Prop :=
          ptsPtr ≠ 0#64 ∧ 2 ≤ nPts ∧ nPts ≤ vkstMaxChain ∧ nPlanes ≤ vkstMaxPlanes ∧
          (0 < nPlanes → plPtr ≠ 0#64) ∧ VkabSurfValid sa ∧ VkabSurfValid sb ∧
          (∀ pl ∈ planes, VkstPlaneValid pl) ∧
          (∀ pt ∈ pts, VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt)
        (¬ inputsValid → rets.1 = BitVec.ofNat 64 vkstErrDegenerate ∧ m' = m) ∧
        (inputsValid →
          let (rc, evts) := vkstDetectSplitEval sa sb pts planes outCap
          rets.1 = BitVec.ofNat 64 rc ∧
          (rc = vkstOk →
            (VkstSplitEvtArrayAt pSplits evts ⋆
             VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * evts.length))
               (outCap - evts.length) ⋆
             VkstSplitOutAt pInfo evts.length ⋆ R) m') ∧
          (rc ≠ vkstOk →
            (VkstSplitEvtSlots pSplits outCap ⋆ VkstWord64Slots pInfo 40 ⋆ R) m'))) X := by
  have hHas : brepVKernelSsiTraceEnv.Has "brep_vkst_detect_branch_and_split"
      vkstDetectBranchAndSplitSpec :=
    vkst_env_has (e := ⟨"brep_vkst_detect_branch_and_split", [i64, i64, i64, i64, i64], [i64],
      vkstDetectBranchAndSplitSpec, false⟩) (by simp [vkstSpecs]) rfl
  have hMemFn : brep_vkst_detect_branch_and_split ∈ brepVKernelSsiTraceMod.fns := by
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  refine ⟨brep_vkst_detect_branch_and_split.body, hMemFn, ?_⟩
  apply vkst_fn_wp hMemFn
  apply hHas (pSa, pSb, pInp, pSplits, pInfo, ()) m _ (fun _ _ _ _ => False)
  dsimp only [vkstDetectBranchAndSplitSpec]
  have hN : ¬(pSa = 0#64 ∨ pSb = 0#64 ∨ pInp = 0#64 ∨ pSplits = 0#64 ∨ pInfo = 0#64) := by
    rintro (h | h | h | h | h); · exact hNe.1 h
    · exact hNe.2.1 h
    · exact hNe.2.2.1 h
    · exact hNe.2.2.2.1 h
    · exact hNe.2.2.2.2 h
  rw [ite_eq_right hN]
  refine ⟨sa, sb, ptsPtr, plPtr, nPts, nPlanes, outCap, pad, pts, planes, R, mR,
    hRmR, hInfoNw, hSaRo, hSbRo, hInpRo, hPtsArr, hPlArr, hPlZero, hMem, ?_⟩
  by_cases hV : ptsPtr ≠ 0#64 ∧ 2 ≤ nPts ∧ nPts ≤ vkstMaxChain ∧ nPlanes ≤ vkstMaxPlanes ∧
      (0 < nPlanes → plPtr ≠ 0#64) ∧ VkabSurfValid sa ∧ VkabSurfValid sb ∧
      (∀ pl ∈ planes, VkstPlaneValid pl) ∧
      (∀ pt ∈ pts, VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt)
  · refine Or.inr ⟨hV, ?_⟩
    split
    · rename_i hOk; intro m' hm'
      exact ⟨fun h => absurd hV h, fun _ => ⟨by rw [hOk], fun _ => hm', fun h => absurd hOk h⟩⟩
    · rename_i hNeOk; intro m' hm'
      exact ⟨fun h => absurd hV h, fun _ => ⟨rfl, fun h => absurd h hNeOk, fun _ => hm'⟩⟩
  · exact Or.inl ⟨hV, ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h hV⟩⟩

/-- 6. Full pointer-graph `NativeSpec` for `brep_vkst_fit_hermite_bezier_seg`. -/
theorem vkstFitHermiteBezierSeg_nativeSpec
    {pInp pOut : BitVec 64} {inp : VkstHermiteInModel}
    {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hNe : pInp ≠ 0#64 ∧ pOut ≠ 0#64)
    (hRmR : R mR) (hInpRo : VkstHermiteInRoAt pInp inp mR)
    (hMem : (VkstWord64Slots pOut 20 ⋆ Eq mR) m) :
    brepVKernelSsiTraceUnit.nativeSpec "brep_vkst_fit_hermite_bezier_seg"
      vkstFitHermiteBezierSegNativeArgs (pInp, pOut, ()) m
      (fun rets m' =>
        (VkstHermiteInValid inp →
          rets.1 = 1#64 ∧ (VkstBezierOutAt pOut (vkstFitHermiteBezier inp) ⋆ R) m') ∧
        (¬ VkstHermiteInValid inp →
          rets.1 = BitVec.ofNat 64 vkstErrDegenerate ∧ m' = m)) X := by
  have hHas : brepVKernelSsiTraceEnv.Has "brep_vkst_fit_hermite_bezier_seg"
      vkstFitHermiteBezierSegSpec :=
    vkst_env_has (e := ⟨"brep_vkst_fit_hermite_bezier_seg", [i64, i64], [i64],
      vkstFitHermiteBezierSegSpec, false⟩) (by simp [vkstSpecs]) rfl
  have hMemFn : brep_vkst_fit_hermite_bezier_seg ∈ brepVKernelSsiTraceMod.fns := by
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  refine ⟨brep_vkst_fit_hermite_bezier_seg.body, hMemFn, ?_⟩
  apply vkst_fn_wp hMemFn
  apply hHas (pInp, pOut, ()) m _ (fun _ _ _ _ => False)
  dsimp only [vkstFitHermiteBezierSegSpec]
  have hN : ¬(pInp = 0#64 ∨ pOut = 0#64) := by
    rintro (h | h); · exact hNe.1 h
    · exact hNe.2 h
  rw [ite_eq_right hN]
  refine ⟨inp, R, mR, hRmR, hInpRo, hMem, ?_⟩
  by_cases hV : VkstHermiteInValid inp
  · exact Or.inl ⟨hV, fun m' hm' => ⟨fun _ => ⟨rfl, hm'⟩, fun h => absurd hV h⟩⟩
  · exact Or.inr ⟨hV, ⟨fun h => absurd h hV, fun _ => ⟨rfl, rfl⟩⟩⟩

/-! ## 3. Concrete Non-Vacuous Witnesses (Plane∩Cylinder Ellipse & Steinmetz Cyl∩Cyl) -/

theorem witVkstEllipseTangentPayload_length : witVkstEllipseTangentPayload.length = 592 := by
  simp only [witVkstEllipseTangentPayload, List.length_append, vkst_encSurf_len,
    vkst_encRatPt3_len, vkst_flatMap_encU64_len, List.length_replicate]

theorem witVkstSteinmetzMarchPayload_length : witVkstSteinmetzMarchPayload.length = 1504 := by
  simp only [witVkstSteinmetzMarchPayload, List.length_append, vkst_encSurf_len,
    vkst_encMarchCfg_len, vkst_flatMap_encU64_len, List.length_replicate]

/-- Concrete Plane∩Cylinder ellipse tangent witness: `brep_vkst_ssi_tangent_q` on
`witVkstTiltPlane ∩ witVkstCylZ5` at `(5, 0, 0)` returns `rc = 1#64`, `status = 1`,
`T = (0, 40, -30)`, and `||T||^2 = 2500`. -/
theorem witVkstEllipseTangent_nativeSpec_ok (base : BitVec 64)
    (hNe : base ≠ 0#64 ∧ base + 128#64 ≠ 0#64 ∧ base + 256#64 ≠ 0#64 ∧ base + 288#64 ≠ 0#64)
    (hNw : (base + 288#64).toNat + 304 < 2 ^ 64) :
    brepVKernelSsiTraceUnit.nativeSpec "brep_vkst_ssi_tangent_q"
      vkstSsiTangentQNativeArgs (base, base + 128#64, base + 256#64, base + 288#64, ())
      (witVkstEllipseTangentPayload.At base)
      (fun rets m' =>
        let res := (vkstSsiTangentEval witVkstTiltPlane witVkstCylZ5 witVkstEllPt).2
        rets.1 = 1#64 ∧
        (VkstTangentOutAt (base + 288#64) res ⋆ fun _ => True) m' ∧
        res.status = vkstTanTransverse ∧
        res.tx = 0 ∧ res.ty = 40 ∧ res.tz = -30 ∧
        vkabI128Val res.normSq = 2500)
      (fun _ _ _ _ => False) := by
  let bA := vkstEncSurf witVkstTiltPlane
  let bB := vkstEncSurf witVkstCylZ5
  let bP := vkstEncRatPt3 witVkstEllPt
  let bO := (List.replicate 38 (0#64)).flatMap vkstEncU64
  have hLA : bA.length = 128 := vkst_encSurf_len _
  have hLB : bB.length = 128 := vkst_encSurf_len _
  have hLP : bP.length = 32 := vkst_encRatPt3_len _
  have hLO : bO.length = 304 := by dsimp only [bO]; rw [vkst_flatMap_encU64_len]; decide
  have hPay : witVkstEllipseTangentPayload = ((bA ++ bB) ++ bP) ++ bO := rfl
  have hSep : (((Eq (bA.At base) ⋆ Eq (bB.At (base + 128#64))) ⋆ Eq (bP.At (base + 256#64))) ⋆
      Eq (bO.At (base + 288#64))) (witVkstEllipseTangentPayload.At base) := by
    have h0 : Eq (witVkstEllipseTangentPayload.At base) (witVkstEllipseTangentPayload.At base) :=
      rfl
    have h1 := Mem.At_append_sep ((bA ++ bB) ++ bP) bO base (by simp [hLA, hLB, hLP, hLO])
    have h2 := Mem.At_append_sep (bA ++ bB) bP base (by simp [hLA, hLB, hLP])
    have h3 := Mem.At_append_sep bA bB base (by simp [hLA, hLB])
    simp only [List.length_append, hLA, hLB, hLP] at h1 h2 h3
    rw [hPay, h1, h2, h3] at h0; exact h0
  obtain ⟨mRo, mOut, hu, hdj, hRoM, hOutM⟩ := sep_iff.mp hSep
  have hSaRo : VkstSurfRoAt base witVkstTiltPlane mRo :=
    vkst_encSurf_roAt (by unfold VkstSurfInRange vkstInI64; decide) (fperm% hRoM : (Eq (bA.At
      base) ⋆ _) mRo)
  have hSbRo : VkstSurfRoAt (base + 128#64) witVkstCylZ5 mRo :=
    vkst_encSurf_roAt (by unfold VkstSurfInRange vkstInI64; decide) (fperm% hRoM : (Eq (bB.At
      (base + 128#64)) ⋆ _) mRo)
  have hPtRo : VkstRatPt3RoAt (base + 256#64) witVkstEllPt mRo :=
    vkst_encRatPt3_roAt (by decide) (fperm% hRoM : (Eq (bP.At (base + 256#64)) ⋆ _) mRo)
  have hOutSl : (VkstWord64Slots (base + 288#64) 38 ⋆ Eq mRo)
      (witVkstEllipseTangentPayload.At base) := by
    have hArr : (array64 (base + 288#64) (List.replicate 38 (0#64)) ⋆ Eq mRo)
        (witVkstEllipseTangentPayload.At base) := by
      have hE := vkst_encU64_list_at (base + 288#64) (List.replicate 38 (0#64)) (by simp)
      have hS0 : (Eq mRo ⋆ Eq (bO.At (base + 288#64))) (witVkstEllipseTangentPayload.At base) :=
        sep_iff.mpr ⟨mRo, mOut, hu, hdj, rfl, hOutM⟩
      have hS : (Eq (bO.At (base + 288#64)) ⋆ Eq mRo) (witVkstEllipseTangentPayload.At base) := by
        fperm hS0
      rw [show bO = (List.replicate 38 (0#64)).flatMap vkstEncU64 from rfl, hE] at hS; exact hS
    simpa only [List.length_replicate] using vkst_array64_to_word64Slots hArr
  have hWit := wit_vkst_ellipse_tangent_ok
  obtain ⟨body, hMemFn, hWp⟩ := vkstSsiTangentQ_nativeSpec (R := fun _ => True)
    (X := fun _ _ _ _ => False) hNe hNw trivial hSaRo hSbRo hPtRo hOutSl
  refine ⟨body, hMemFn, wp_mono (fun rets m' h => ?_) (fun _ _ _ _ h => h) _ _ hWp⟩
  generalize hEv : vkstSsiTangentEval witVkstTiltPlane witVkstCylZ5 witVkstEllPt = ev at h hWit ⊢
  rcases ev with ⟨trc, res⟩
  dsimp only at h hWit ⊢
  obtain ⟨hRc, hOkM, _⟩ := h.1 ⟨hWit.1, hWit.2.1⟩
  have hNorm : vkabI128Val res.normSq = 2500 := by
    have hEq := congrArg (fun x => vkabI128Val x.2.normSq) hEv
    rw [← hEq]; decide
  exact ⟨by rw [hWit.2.2.1] at hRc; exact hRc, hOkM hWit.2.2.1, hWit.2.2.2.1, hWit.2.2.2.2.1,
    hWit.2.2.2.2.2.1, hWit.2.2.2.2.2.2, hNorm⟩

/-- Concrete Steinmetz `CylX(R=10) ∩ CylZ(R=10)` SSI curve march witness:
`brep_vkst_march_ssi_segment` executes 4 certified predictor-corrector steps returning
`rc = 1#64`, `nPts = 5`, `stopReason = 4` (`STOP_MAX_STEPS`), with all 5 samples certified on
both cylinders! -/
theorem witVkstSteinmetzMarch_nativeSpec_ok (base : BitVec 64)
    (hNe : base ≠ 0#64 ∧ base + 128#64 ≠ 0#64 ∧ base + 256#64 ≠ 0#64 ∧
      base + 432#64 ≠ 0#64 ∧ base + 688#64 ≠ 0#64)
    (hNw : (base + 688#64).toNat + 816 < 2 ^ 64 ∧
      (base + 432#64).toNat + 32 * 8 < 2 ^ 64 ∧ (base + 256#64).toNat + 176 < 2 ^ 64) :
    brepVKernelSsiTraceUnit.nativeSpec "brep_vkst_march_ssi_segment"
      vkstMarchSsiSegmentNativeArgs
      (base, base + 128#64, base + 256#64, base + 432#64, base + 688#64, ())
      (witVkstSteinmetzMarchPayload.At base)
      (fun rets m' =>
        let (_, pts, info) := vkstMarchSsiEval witVkstCylX10 witVkstCylZ10 witVkstSteinmetzCfg
        rets.1 = 1#64 ∧
        (VkstRatPt3ArrayAt (base + 432#64) pts ⋆
         VkstRatPt3Slots (base + 432#64 + BitVec.ofNat 64 (32 * pts.length)) (8 - pts.length) ⋆
         VkstMarchOutAt (base + 688#64) info ⋆ fun _ => True) m' ∧
        pts.length = 5 ∧ info.nPts = 5 ∧ info.stopReason = vkstStopMaxSteps)
      (fun _ _ _ _ => False) := by
  let bA := vkstEncSurf witVkstCylX10
  let bB := vkstEncSurf witVkstCylZ10
  let bC := vkstEncMarchCfg witVkstSteinmetzCfg
  let bPts := (List.replicate 32 (0#64)).flatMap vkstEncU64
  let bInf := (List.replicate 102 (0#64)).flatMap vkstEncU64
  have hLA : bA.length = 128 := vkst_encSurf_len _
  have hLB : bB.length = 128 := vkst_encSurf_len _
  have hLC : bC.length = 176 := vkst_encMarchCfg_len _
  have hLPts : bPts.length = 256 := by dsimp only [bPts]; rw [vkst_flatMap_encU64_len]; decide
  have hLInf : bInf.length = 816 := by dsimp only [bInf]; rw [vkst_flatMap_encU64_len]; decide
  have hPay : witVkstSteinmetzMarchPayload = (((bA ++ bB) ++ bC) ++ bPts) ++ bInf := rfl
  have hSep : ((((Eq (bA.At base) ⋆ Eq (bB.At (base + 128#64))) ⋆ Eq (bC.At (base + 256#64))) ⋆
      Eq (bPts.At (base + 432#64))) ⋆ Eq (bInf.At (base + 688#64)))
      (witVkstSteinmetzMarchPayload.At base) := by
    have h0 : Eq (witVkstSteinmetzMarchPayload.At base) (witVkstSteinmetzMarchPayload.At base) :=
      rfl
    have h1 := Mem.At_append_sep (((bA ++ bB) ++ bC) ++ bPts) bInf base
      (by simp [hLA, hLB, hLC, hLPts, hLInf])
    have h2 := Mem.At_append_sep ((bA ++ bB) ++ bC) bPts base (by simp [hLA, hLB, hLC, hLPts])
    have h3 := Mem.At_append_sep (bA ++ bB) bC base (by simp [hLA, hLB, hLC])
    have h4 := Mem.At_append_sep bA bB base (by simp [hLA, hLB])
    simp only [List.length_append, hLA, hLB, hLC, hLPts] at h1 h2 h3 h4
    rw [hPay, h1, h2, h3, h4] at h0; exact h0
  have hSep2 : ((Eq (bA.At base) ⋆ Eq (bB.At (base + 128#64)) ⋆ Eq (bC.At (base + 256#64))) ⋆
      (Eq (bPts.At (base + 432#64)) ⋆ Eq (bInf.At (base + 688#64))))
      (witVkstSteinmetzMarchPayload.At base) := by fperm hSep
  obtain ⟨mRo, mOut, hu, hdj, hRoM, hOutM⟩ := sep_iff.mp hSep2
  have hSaRo : VkstSurfRoAt base witVkstCylX10 mRo :=
    vkst_encSurf_roAt (by unfold VkstSurfInRange vkstInI64; decide) (fperm% hRoM : (Eq (bA.At
      base) ⋆ _) mRo)
  have hSbRo : VkstSurfRoAt (base + 128#64) witVkstCylZ10 mRo :=
    vkst_encSurf_roAt (by unfold VkstSurfInRange vkstInI64; decide) (fperm% hRoM : (Eq (bB.At
      (base + 128#64)) ⋆ _) mRo)
  have hCfgRo : VkstMarchCfgRoAt (base + 256#64) witVkstSteinmetzCfg mRo :=
    vkst_encMarchCfg_roAt (by decide) (fperm% hRoM : (Eq (bC.At (base + 256#64)) ⋆ _) mRo)
  have hOutSl : (VkstRatPt3Slots (base + 432#64) witVkstSteinmetzCfg.outCap ⋆
      VkstWord64Slots (base + 688#64) 102 ⋆ Eq mRo)
      (witVkstSteinmetzMarchPayload.At base) := by
    have hE1 := vkst_encU64_list_at (base + 432#64) (List.replicate 32 (0#64)) (by simp)
    have hE2 := vkst_encU64_list_at (base + 688#64) (List.replicate 102 (0#64)) (by simp)
    have hS0 : ((Eq (bPts.At (base + 432#64)) ⋆ Eq (bInf.At (base + 688#64))) ⋆ Eq mRo)
        (witVkstSteinmetzMarchPayload.At base) :=
      by have := sep_iff.mpr ⟨mRo, mOut, hu, hdj, rfl, hOutM⟩; fperm this
    rw [show bPts = (List.replicate 32 (0#64)).flatMap vkstEncU64 from rfl,
      show bInf = (List.replicate 102 (0#64)).flatMap vkstEncU64 from rfl, hE1, hE2] at hS0
    have hS1 := vkst_array64_to_word64Slots (fperm% hS0 : (array64 (base + 432#64) _ ⋆ _) _)
    have hS2 := vkst_array64_to_word64Slots (fperm% hS1 : (array64 (base + 688#64) _ ⋆ _) _)
    simp only [List.length_replicate] at hS2
    have hS3 := vkst_word64Slots_to_ratPt3Slots (n := 8) (fperm% hS2 : (VkstWord64Slots (base +
      432#64) 32 ⋆ _) _)
    fperm hS3
  have hWit := wit_vkst_steinmetz_march_ok
  obtain ⟨body, hMemFn, hWp⟩ := vkstMarchSsiSegment_nativeSpec (R := fun _ => True)
    (X := fun _ _ _ _ => False) hNe hNw.1 hNw.2.1 hNw.2.2 trivial hSaRo hSbRo hCfgRo hOutSl
  refine ⟨body, hMemFn, wp_mono (fun rets m' h => ?_) (fun _ _ _ _ h => h) _ _ hWp⟩
  generalize hEv : vkstMarchSsiEval witVkstCylX10 witVkstCylZ10 witVkstSteinmetzCfg = ev at h hWit ⊢
  rcases ev with ⟨rc, pts, info⟩
  dsimp only at h hWit ⊢
  obtain ⟨hRc, hOutM'⟩ := h.2.2.2 (by decide) hWit.1 hWit.2.1
  have hCert := vkst_march_ssi_chain_certified hWit.1 hWit.2.1 hEv
  exact ⟨by rw [hWit.2.2.1] at hRc; exact hRc, hOutM',
    hCert.1.symm.trans hWit.2.2.2.1, hWit.2.2.2.1, hWit.2.2.2.2⟩

#assert_std3 vkstEvalSurfGradQ_nativeSpec
#assert_std3 vkstSsiTangentQ_nativeSpec
#assert_std3 vkstNewtonProjectStep_nativeSpec
#assert_std3 vkstMarchSsiSegment_nativeSpec
#assert_std3 vkstDetectBranchAndSplit_nativeSpec
#assert_std3 vkstFitHermiteBezierSeg_nativeSpec
#assert_std3 witVkstEllipseTangentPayload_length
#assert_std3 witVkstSteinmetzMarchPayload_length
#assert_std3 witVkstEllipseTangent_nativeSpec_ok
#assert_std3 witVkstSteinmetzMarch_nativeSpec_ok

end

end LeanQbe.T.Examples.BRep.Proofs
