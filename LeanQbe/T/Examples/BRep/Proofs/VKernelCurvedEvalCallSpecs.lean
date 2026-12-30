/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalUnit
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalMath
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
# Arch-Free `QbeCallSpec`, `NativeSpec`, & Curved Eval Witnesses (`NativeBRepVKernelCurvedEval`)
  (`BRep/Proofs/VKernelCurvedEvalCallSpecs.lean`)

Provides arch-free contracts lifted by both `Amd64` and `Arm64`
`NativeBRepVKernelCurvedEvalSoundness` (`<= std3`, `0 sorry`, `100% #assert_std3`):
1. `vkceArrangeUv2d_nativeSpec` (`brep_vkce_arrange_uv_2d`)
2. `vkceUvPointWinding_nativeSpec` (`brep_vkce_uv_point_winding`)
3. `vkceCheckSurf_nativeSpec` (`brep_vkce_check_surf`)
4. `vkceCertifySsiMonotoneChain_nativeSpec` (`brep_vkce_certify_ssi_monotone_chain`)
5. `vkceAccumulatePolyVolArea_nativeSpec` (`brep_vkce_accumulate_poly_vol_area`)
6. `vkceMergeShellVolBounds_nativeSpec` (`brep_vkce_merge_shell_vol_bounds`)
7. `witVkceHollowBoxPayload` (`400` B) & `witVkceMergeShellVolBounds_nativeSpec_ok`:
   concrete position-independent hollow-box (`[0, 10]^3 \ [2, 8]^3`, `BREP_WITH_VOIDS`)
   witness returning `rc = 1#64`, `totalVol6 = 4704 > 0`, `totalArea2 = 1632`, `nOuter = 1`,
   `nCavity = 1`, and tight AABB `[0, 10]^3`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Native
open LeanQbe.T.Exec
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

@[expose] public section

def vkceArrangeUv2dNativeArgs : List NativeArg :=
  [.imm 0, .imm 0, .imm 0, .imm 0, .imm 0]

def vkceUvPointWindingNativeArgs : List NativeArg :=
  [.imm 0, .imm 0, .imm 0, .imm 0, .imm 0]

def vkceCheckSurfNativeArgs : List NativeArg :=
  [.imm 0]

def vkceCertifySsiMonotoneChainNativeArgs : List NativeArg :=
  [.imm 0, .imm 0, .imm 0, .imm 0, .imm 0]

def vkceAccumulatePolyVolAreaNativeArgs : List NativeArg :=
  [.imm 0, .imm 0, .imm 0, .imm 0]

def vkceMergeShellVolBoundsNativeArgs : List NativeArg :=
  [.imm 0, .imm 0, .imm 0]

/-- 16 `u64`/`i64` words (`128` B) encoding one `BrepVkceShellDesc`. -/
def vkceShellDescWords (sh : VkceShellDescModel) : List (BitVec 64) :=
  [ BitVec.ofNat 64 sh.vol6.lo, BitVec.ofInt 64 sh.vol6.hi
  , BitVec.ofNat 64 sh.vol6Err.lo, BitVec.ofInt 64 sh.vol6Err.hi
  , BitVec.ofNat 64 sh.area2Lo.lo, BitVec.ofInt 64 sh.area2Lo.hi
  , BitVec.ofNat 64 sh.area2Hi.lo, BitVec.ofInt 64 sh.area2Hi.hi
  , BitVec.ofInt 64 sh.minX, BitVec.ofInt 64 sh.minY, BitVec.ofInt 64 sh.minZ
  , BitVec.ofInt 64 sh.maxX, BitVec.ofInt 64 sh.maxY, BitVec.ofInt 64 sh.maxZ
  , BitVec.ofNat 64 sh.isCavity, BitVec.ofNat 64 sh.pad ]

/-- Exact 8-byte little-endian encoding of a 64-bit word. -/
def vkceEncU64 (v : BitVec 64) : List UInt8 :=
  Int.toBytes 8 v.toInt

/-- Exact 128-byte LP64 encoding of a `BrepVkceShellDesc`. -/
def vkceEncShellDesc (sh : VkceShellDescModel) : List UInt8 :=
  (vkceShellDescWords sh).flatMap vkceEncU64

/-- Position-independent 400-byte payload (`witVkceHollowBoxShells` at `[0..256)` +
zeroed 144-byte `BrepVkceMergedSolid` output slot at `[256..400)`). -/
def witVkceHollowBoxPayload : List UInt8 :=
  (witVkceHollowBoxShells.flatMap vkceEncShellDesc) ++
    (List.replicate 18 (0#64)).flatMap vkceEncU64

end

/-! ## 1. Internal Byte-Slice & Env Helpers -/

private theorem vkce_specs_nodup : (vkceSpecs.map SpecEntry.name).Nodup := by
  have h1 : vkceSpecs.map SpecEntry.name = brepVKernelCurvedEvalMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepVKernelCurvedEvalSpecs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]; exact (List.nodup_append.mp brepVKernelCurvedEvalMod_ok.nodup).1

private theorem vkce_env_has {e : SpecEntry} (hmem : e ∈ vkceSpecs)
    (hnoex : e.noExit = false) : brepVKernelCurvedEvalEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self vkce_specs_nodup).has_of_noExit_false hmem hnoex

private theorem vkce_fn_wp {f : Fn} (hf : f ∈ brepVKernelCurvedEvalMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : brepVKernelCurvedEvalEnv f.name f.as f.rs xs m Q X) :
    Func.wp brepVKernelCurvedEvalEnv f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (brepVKernelCurvedEvalMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

private theorem vkce_encU64_len (v : BitVec 64) : (vkceEncU64 v).length = 8 := by
  simp [vkceEncU64, Int.toBytes_length]

private theorem vkce_flatMap_encU64_len (ws : List (BitVec 64)) :
    (ws.flatMap vkceEncU64).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.flatMap_cons, List.length_append, vkce_encU64_len, ih, List.length_cons]
    omega

private theorem vkce_encU64_list_at (ptr : BitVec 64) (ws : List (BitVec 64))
    (hLen : 8 * ws.length ≤ 2 ^ 64) :
    Eq ((ws.flatMap vkceEncU64).At ptr) = array64 ptr ws := by
  induction ws generalizing ptr with
  | nil =>
    funext m; apply propext
    rw [array64_nil, emp_iff, List.flatMap_nil, list_At_nil_eq_empty]; exact eq_comm
  | cons w rest ih =>
    simp only [List.flatMap_cons, array64]
    have hL : (vkceEncU64 w).length + (rest.flatMap vkceEncU64).length ≤ 2 ^ 64 := by
      rw [vkce_encU64_len, vkce_flatMap_encU64_len]; simp at hLen; omega
    rw [Mem.At_append_sep (vkceEncU64 w) (rest.flatMap vkceEncU64) ptr hL, vkce_encU64_len,
      show Eq ((vkceEncU64 w).At ptr) = cell64 ptr w from rfl,
      show ptr + BitVec.ofNat 64 8 = ptr + 8#64 from rfl,
      ih (ptr + 8#64) (by simp at hLen; omega)]
    rfl

private theorem vkce_array64_load_i {ptr : BitVec 64} {ws : List (BitVec 64)} {i : Nat}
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

private theorem vkce_array64_to_word64Slots {ptr : BitVec 64} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 ptr ws ⋆ R) m) :
    (VkceWord64Slots ptr ws.length ⋆ R) m := by
  induction ws generalizing ptr R m with
  | nil => simpa [array64, VkceWord64Slots] using hm
  | cons w rest ih =>
    simp only [array64, List.length_cons, VkceWord64Slots] at hm ⊢
    obtain ⟨m1, m2, hu, hdj, hC, hRest⟩ :=
      sep_iff.mp (fperm% hm : (cell64 ptr w ⋆ (array64 (ptr + 8#64) rest ⋆ R)) m)
    have hSub := ih (ptr := ptr + 8#64) (R := R) hRest
    have hEx : ((fun mx => ∃ v : BitVec 64, cell64 ptr v mx) ⋆
        (VkceWord64Slots (ptr + 8#64) rest.length ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨w, hC⟩, hSub⟩
    fperm hEx

private theorem vkce_shellDescWords_len (sh : VkceShellDescModel) :
    (vkceShellDescWords sh).length = 16 := rfl

private theorem vkce_encShellDesc_roAt {ptr : BitVec 64} {sh : VkceShellDescModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hBnd : sh.vol6.lo < 2 ^ 64 ∧ vkceInI64 sh.vol6.hi ∧
      sh.vol6Err.lo < 2 ^ 64 ∧ vkceInI64 sh.vol6Err.hi ∧
      sh.area2Lo.lo < 2 ^ 64 ∧ vkceInI64 sh.area2Lo.hi ∧
      sh.area2Hi.lo < 2 ^ 64 ∧ vkceInI64 sh.area2Hi.hi ∧
      vkceInI64 sh.minX ∧ vkceInI64 sh.minY ∧ vkceInI64 sh.minZ ∧
      vkceInI64 sh.maxX ∧ vkceInI64 sh.maxY ∧ vkceInI64 sh.maxZ ∧
      sh.isCavity < 2 ^ 64 ∧ sh.pad < 2 ^ 64)
    (hm : (Eq ((vkceEncShellDesc sh).At ptr) ⋆ R) m) :
    VkceShellDescRoAt ptr sh m := by
  have hLen16 := vkce_shellDescWords_len sh
  rw [vkceEncShellDesc,
    vkce_encU64_list_at ptr (vkceShellDescWords sh) (by rw [hLen16]; decide)] at hm
  have hLd := fun (i : Nat) (hi : i < (vkceShellDescWords sh).length) =>
    vkce_array64_load_i hi hm
  have hA : ∀ a b : BitVec 64, ptr + a + b = ptr + (a + b) := fun a b => BitVec.add_assoc ..
  refine ⟨hBnd.2.2.2.2.2.2.2.2.1, hBnd.2.2.2.2.2.2.2.2.2.1, hBnd.2.2.2.2.2.2.2.2.2.2.1,
    hBnd.2.2.2.2.2.2.2.2.2.2.2.1, hBnd.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hBnd.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hBnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hBnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    ⟨hBnd.1, hBnd.2.1,
      by simpa [vkceShellDescWords] using hLd 0 (by omega),
      by simpa [vkceShellDescWords] using hLd 1 (by omega)⟩,
    ⟨hBnd.2.2.1, hBnd.2.2.2.1,
      by simpa [hA, vkceShellDescWords] using hLd 2 (by omega),
      by simpa [hA, vkceShellDescWords] using hLd 3 (by omega)⟩,
    ⟨hBnd.2.2.2.2.1, hBnd.2.2.2.2.2.1,
      by simpa [hA, vkceShellDescWords] using hLd 4 (by omega),
      by simpa [hA, vkceShellDescWords] using hLd 5 (by omega)⟩,
    ⟨hBnd.2.2.2.2.2.2.1, hBnd.2.2.2.2.2.2.2.1,
      by simpa [hA, vkceShellDescWords] using hLd 6 (by omega),
      by simpa [hA, vkceShellDescWords] using hLd 7 (by omega)⟩,
    by simpa [vkceShellDescWords] using hLd 8 (by omega),
    by simpa [vkceShellDescWords] using hLd 9 (by omega),
    by simpa [vkceShellDescWords] using hLd 10 (by omega),
    by simpa [vkceShellDescWords] using hLd 11 (by omega),
    by simpa [vkceShellDescWords] using hLd 12 (by omega),
    by simpa [vkceShellDescWords] using hLd 13 (by omega),
    by simpa [vkceShellDescWords] using hLd 14 (by omega),
    by simpa [vkceShellDescWords] using hLd 15 (by omega)⟩

/-! ## 2. Arch-Free `NativeSpec` Contracts for All 6 Exports -/

public section

/-- 1. Full pointer-graph `NativeSpec` for `brep_vkce_arrange_uv_2d`. -/
theorem vkceArrangeUv2d_nativeSpec
    {pDesc pSegs pHes pLoops pScr vPtr oPtr visPtr : BitVec 64}
    {desc : VkceUvArrDescModel} {segs : List VkceUvSegModel}
    {vCap nV0 nH0 nL0 pad0 : Nat} {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hNe : pDesc ≠ 0#64 ∧ pSegs ≠ 0#64 ∧ pHes ≠ 0#64 ∧ pLoops ≠ 0#64 ∧ pScr ≠ 0#64)
    (hPtrNe : vPtr ≠ 0#64 ∧ oPtr ≠ 0#64 ∧ visPtr ≠ 0#64)
    (hDescOk : 1 ≤ desc.nSegs ∧ desc.nSegs ≤ vkceMaxSegs ∧
      0 ≤ desc.uPeriod ∧ desc.uPeriod ≤ vkceUvBound ∧
      2 * desc.nSegs ≤ desc.heCap ∧ 1 ≤ desc.loopCap)
    (hRmR : R mR) (hDescRo : VkceUvArrDescRoAt pDesc desc mR)
    (hSegsLen : segs.length = desc.nSegs) (hSegsRo : VkceUvSegRoArrayAt pSegs segs mR)
    (hMem : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV0 nH0 nL0 pad0 ⋆
      VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr desc.heCap ⋆
      VkceWord64Slots visPtr desc.heCap ⋆ VkceUvHeSlots pHes desc.heCap ⋆
      VkceUvLoopSlots pLoops desc.loopCap ⋆ Eq mR) m) :
    brepVKernelCurvedEvalUnit.nativeSpec "brep_vkce_arrange_uv_2d"
      vkceArrangeUv2dNativeArgs (pDesc, pSegs, pHes, pLoops, pScr, ()) m
      (fun rets m' =>
        let (rc, verts, hes, loops) := vkceArrangeUv2dEval desc segs vCap
        rets.1 = BitVec.ofNat 64 rc ∧
        (rc = vkceOk →
          (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr
             verts.length hes.length loops.length pad0 ⋆
           VkceUvPtArrayAt vPtr verts ⋆
           VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
           VkceWord64Slots oPtr desc.heCap ⋆ VkceWord64Slots visPtr desc.heCap ⋆
           VkceUvHeArrayAt pHes hes ⋆
           VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * hes.length)) (desc.heCap - hes.length) ⋆
           VkceUvLoopArrayAt pLoops loops ⋆
           VkceUvLoopSlots (pLoops + BitVec.ofNat 64 (48 * loops.length))
             (desc.loopCap - loops.length) ⋆
           R) m') ∧
        (rc ≠ vkceOk →
          ∃ nV' nH' nL',
            (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV' nH' nL' pad0 ⋆
             VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr desc.heCap ⋆
             VkceWord64Slots visPtr desc.heCap ⋆ VkceUvHeSlots pHes desc.heCap ⋆
             VkceUvLoopSlots pLoops desc.loopCap ⋆ R) m')) X := by
  have hHas : brepVKernelCurvedEvalEnv.Has "brep_vkce_arrange_uv_2d" vkceArrangeUv2dSpec :=
    vkce_env_has (e := ⟨"brep_vkce_arrange_uv_2d", [i64, i64, i64, i64, i64], [i64],
      vkceArrangeUv2dSpec, false⟩) (by simp [vkceSpecs]) rfl
  have hMemFn : brep_vkce_arrange_uv_2d ∈ brepVKernelCurvedEvalMod.fns := by
    simp [brepVKernelCurvedEvalMod, brepVKernelCurvedEval_fns]
  refine ⟨brep_vkce_arrange_uv_2d.body, hMemFn, ?_⟩
  apply vkce_fn_wp hMemFn
  apply hHas (pDesc, pSegs, pHes, pLoops, pScr, ()) m _ (fun _ _ _ _ => False)
  dsimp only [vkceArrangeUv2dSpec]
  rw [ite_eq_right (by
    rintro (h | h | h | h | h); exact hNe.1 h; exact hNe.2.1 h
    exact hNe.2.2.1 h; exact hNe.2.2.2.1 h; exact hNe.2.2.2.2 h)]
  refine ⟨desc, segs, vPtr, oPtr, visPtr, vCap, nV0, nH0, nL0, pad0, R, mR, hRmR, hDescRo, ?_⟩
  rw [ite_eq_right (by
        rintro (h | h | h); exact hPtrNe.1 h; exact hPtrNe.2.1 h; exact hPtrNe.2.2 h),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨hSegsLen, hSegsRo, hMem, ?_⟩
  split
  · rename_i hOk; intro m' hm'; exact ⟨by rw [hOk], fun _ => hm', fun h => absurd hOk h⟩
  · rename_i hNeOk; intro m' nV' nH' nL' hm'
    exact ⟨rfl, fun h => absurd h hNeOk, fun _ => ⟨nV', nH', nL', hm'⟩⟩

/-- 2. Full pointer-graph `NativeSpec` for `brep_vkce_uv_point_winding`. -/
theorem vkceUvPointWinding_nativeSpec
    {pPts pRings nRings pQuery pOutW w0 : BitVec 64}
    {pts : List VkceUvPtModel} {rings : List VkceUvRingSpanModel} {query : VkceUvPtModel}
    {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hNe : pPts ≠ 0#64 ∧ pRings ≠ 0#64 ∧ pQuery ≠ 0#64 ∧ pOutW ≠ 0#64)
    (hnRings : 1 ≤ nRings.toNat ∧ nRings.toNat ≤ vkceMaxRings)
    (hRmR : R mR) (hRLen : rings.length = nRings.toNat)
    (hQRo : VkceUvPtRoAt pQuery query mR)
    (hRingsRo : VkceUvRingSpanRoArrayAt pRings rings mR)
    (hSpanIn : ∀ r ∈ rings, 3 ≤ r.count ∧ r.start + r.count ≤ vkceMaxPolyPts →
      r.start + r.count ≤ pts.length)
    (hPtsRo : VkceUvPtRoArrayAt pPts pts mR)
    (hMem : (cell64 pOutW w0 ⋆ Eq mR) m) :
    brepVKernelCurvedEvalUnit.nativeSpec "brep_vkce_uv_point_winding"
      vkceUvPointWindingNativeArgs (pPts, pRings, nRings, pQuery, pOutW, ()) m
      (fun rets m' =>
        (VkceUvWindInputValid pts rings query →
          let (rc, w) := vkceUvPointWindingRes pts rings query
          rets.1 = BitVec.ofNat 64 rc ∧ (cell64 pOutW (BitVec.ofInt 64 w) ⋆ R) m') ∧
        (¬ VkceUvWindInputValid pts rings query →
          rets.1 = BitVec.ofNat 64 vkceWindErr ∧ m' = m)) X := by
  have hHas : brepVKernelCurvedEvalEnv.Has "brep_vkce_uv_point_winding" vkceUvPointWindingSpec :=
    vkce_env_has (e := ⟨"brep_vkce_uv_point_winding", [i64, i64, i64, i64, i64], [i64],
      vkceUvPointWindingSpec, false⟩) (by simp [vkceSpecs]) rfl
  have hMemFn : brep_vkce_uv_point_winding ∈ brepVKernelCurvedEvalMod.fns := by
    simp [brepVKernelCurvedEvalMod, brepVKernelCurvedEval_fns]
  refine ⟨brep_vkce_uv_point_winding.body, hMemFn, ?_⟩
  apply vkce_fn_wp hMemFn
  apply hHas (pPts, pRings, nRings, pQuery, pOutW, ()) m _ (fun _ _ _ _ => False)
  dsimp only [vkceUvPointWindingSpec]
  rw [ite_eq_right (by
        rintro (h | h | h | h); exact hNe.1 h; exact hNe.2.1 h
        exact hNe.2.2.1 h; exact hNe.2.2.2 h),
      ite_eq_right (by omega)]
  refine ⟨pts, rings, query, w0, R, mR, hRmR, hRLen, hQRo, hRingsRo, hSpanIn, hPtsRo, hMem, ?_⟩
  by_cases hV : VkceUvWindInputValid pts rings query
  · exact Or.inl ⟨hV, fun m' hm' => ⟨fun _ => ⟨rfl, hm'⟩, fun h => absurd hV h⟩⟩
  · exact Or.inr ⟨hV, ⟨fun h => absurd h hV, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- 3. Full biconditional `NativeSpec` for `brep_vkce_check_surf`. -/
theorem vkceCheckSurf_nativeSpec
    {pSurf : BitVec 64} {s : VkabSurfModel} {m : Mem 64} {X : XPost}
    (hNe : pSurf ≠ 0#64) (hRo : VkceSurfRoAt pSurf s m) :
    brepVKernelCurvedEvalUnit.nativeSpec "brep_vkce_check_surf"
      vkceCheckSurfNativeArgs (pSurf, ()) m
      (fun rets m' => m' = m ∧
        (rets.1 = 1#64 ∨ rets.1 = BitVec.ofNat 64 vkceErrDegenerate) ∧
        (rets.1 = 1#64 ↔ VkabSurfValid s)) X := by
  have hHas : brepVKernelCurvedEvalEnv.Has "brep_vkce_check_surf" vkceCheckSurfSpec :=
    vkce_env_has (e := ⟨"brep_vkce_check_surf", [i64], [i64], vkceCheckSurfSpec, false⟩)
      (by simp [vkceSpecs]) rfl
  have hMemFn : brep_vkce_check_surf ∈ brepVKernelCurvedEvalMod.fns := by
    simp [brepVKernelCurvedEvalMod, brepVKernelCurvedEval_fns]
  refine ⟨brep_vkce_check_surf.body, hMemFn, ?_⟩
  apply vkce_fn_wp hMemFn
  apply hHas (pSurf, ()) m _ (fun _ _ _ _ => False)
  dsimp only [vkceCheckSurfSpec]
  rw [ite_eq_right hNe]
  exact ⟨s, hRo, fun rc hRng hIff => ⟨rfl, hRng, hIff⟩⟩

/-- 4. Full pointer-graph `NativeSpec` for `brep_vkce_certify_ssi_monotone_chain`. -/
theorem vkceCertifySsiMonotoneChain_nativeSpec
    {pSa pSb pPts pCfg pOut epPtr bzPtr : BitVec 64}
    {sa sb : VkabSurfModel} {pts eps bz : List VkceSsiSampleModel} {cfg : VkceSsiCertCfgModel}
    {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hNe : pSa ≠ 0#64 ∧ pSb ≠ 0#64 ∧ pPts ≠ 0#64 ∧ pCfg ≠ 0#64 ∧ pOut ≠ 0#64)
    (hRmR : R mR)
    (hSaRo : VkceSurfRoAt pSa sa mR) (hSbRo : VkceSurfRoAt pSb sb mR)
    (hCfgRo : VkceSsiCertCfgRoAt pCfg cfg epPtr bzPtr mR)
    (hPtsRo : 2 ≤ cfg.nPts ∧ cfg.nPts ≤ vkceMaxSamples →
      pts.length = cfg.nPts ∧ VkceSsiSampleRoArrayAt pPts pts mR)
    (hEpsRo : cfg.hasEndpoints = 1 ∧ epPtr ≠ 0#64 →
      2 ≤ eps.length ∧ VkceSsiSampleRoArrayAt epPtr eps mR)
    (hBzRo : cfg.hasBezier = 1 ∧ bzPtr ≠ 0#64 →
      4 ≤ bz.length ∧ VkceSsiSampleRoArrayAt bzPtr bz mR)
    (hMem : (VkceWord64Slots pOut 8 ⋆ Eq mR) m) :
    brepVKernelCurvedEvalUnit.nativeSpec "brep_vkce_certify_ssi_monotone_chain"
      vkceCertifySsiMonotoneChainNativeArgs (pSa, pSb, pPts, pCfg, pOut, ()) m
      (fun rets m' =>
        let ok :=
          (cfg.hasEndpoints = 1 → epPtr ≠ 0#64) ∧
          (cfg.hasBezier = 1 → bzPtr ≠ 0#64) ∧
          VkceSsiChainCertOk sa sb pts cfg eps bz
        (ok → rets.1 = 1#64 ∧ (VkceSsiCertOutAt pOut (vkceSsiChainCertOut pts cfg bz) ⋆ R) m') ∧
        (¬ ok → rets.1 = BitVec.ofNat 64 vkceErrCertFail ∧ m' = m)) X := by
  have hHas : brepVKernelCurvedEvalEnv.Has "brep_vkce_certify_ssi_monotone_chain"
      vkceCertifySsiMonotoneChainSpec :=
    vkce_env_has (e := ⟨"brep_vkce_certify_ssi_monotone_chain",
      [i64, i64, i64, i64, i64], [i64], vkceCertifySsiMonotoneChainSpec, false⟩)
      (by simp [vkceSpecs]) rfl
  have hMemFn : brep_vkce_certify_ssi_monotone_chain ∈ brepVKernelCurvedEvalMod.fns := by
    simp [brepVKernelCurvedEvalMod, brepVKernelCurvedEval_fns]
  refine ⟨brep_vkce_certify_ssi_monotone_chain.body, hMemFn, ?_⟩
  apply vkce_fn_wp hMemFn
  apply hHas (pSa, pSb, pPts, pCfg, pOut, ()) m _ (fun _ _ _ _ => False)
  dsimp only [vkceCertifySsiMonotoneChainSpec]
  rw [ite_eq_right (by
    rintro (h | h | h | h | h); exact hNe.1 h; exact hNe.2.1 h
    exact hNe.2.2.1 h; exact hNe.2.2.2.1 h; exact hNe.2.2.2.2 h)]
  refine ⟨sa, sb, pts, eps, bz, cfg, epPtr, bzPtr, R, mR, hRmR, hSaRo, hSbRo, hCfgRo,
    hPtsRo, hEpsRo, hBzRo, hMem, ?_⟩
  by_cases hOk : (cfg.hasEndpoints = 1 → epPtr ≠ 0#64) ∧ (cfg.hasBezier = 1 → bzPtr ≠ 0#64) ∧
      VkceSsiChainCertOk sa sb pts cfg eps bz
  · exact Or.inl ⟨hOk.1, hOk.2.1, hOk.2.2,
      fun m' hm' => ⟨fun _ => ⟨rfl, hm'⟩, fun h => absurd hOk h⟩⟩
  · exact Or.inr ⟨hOk, ⟨fun h => absurd h hOk, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- 5. Full pointer-graph `NativeSpec` for `brep_vkce_accumulate_poly_vol_area`. -/
theorem vkceAccumulatePolyVolArea_nativeSpec
    {pTris nTris resetAcc pAcc : BitVec 64}
    {tris : List VkceTri3Model} {acc0 : VkceVolAreaAccModel}
    {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hNe : pTris ≠ 0#64 ∧ pAcc ≠ 0#64)
    (hnTris : 1 ≤ nTris.toNat ∧ nTris.toNat ≤ vkceMaxTris)
    (hInit : resetAcc.toNat ≤ 1)
    (hRmR : R mR) (hLen : tris.length = nTris.toNat)
    (hTrisRo : VkceTri3RoArrayAt pTris tris mR)
    (hMem : (VkceVolAreaAccAt pAcc acc0 ⋆ Eq mR) m) :
    brepVKernelCurvedEvalUnit.nativeSpec "brep_vkce_accumulate_poly_vol_area"
      vkceAccumulatePolyVolAreaNativeArgs (pTris, nTris, resetAcc, pAcc, ()) m
      (fun rets m' =>
        let capFail := resetAcc.toNat = 0 ∧
          (vkceMaxTris < acc0.nTris ∨ vkceMaxTris < acc0.nTris + tris.length)
        let ok := ¬ capFail ∧ (resetAcc.toNat = 0 → VkceAccInRange acc0) ∧
          (∀ t ∈ tris, VkceTri3Valid t)
        (capFail → rets.1 = BitVec.ofNat 64 vkceErrCapacity ∧ m' = m) ∧
        (ok → rets.1 = 1#64 ∧
          (VkceVolAreaAccAt pAcc (vkceAccPolyVolArea acc0 tris resetAcc.toNat) ⋆ R) m') ∧
        (¬ capFail ∧ ¬ ok → rets.1 = BitVec.ofNat 64 vkceErrDegenerate ∧ m' = m)) X := by
  have hHas : brepVKernelCurvedEvalEnv.Has "brep_vkce_accumulate_poly_vol_area"
      vkceAccumulatePolyVolAreaSpec :=
    vkce_env_has (e := ⟨"brep_vkce_accumulate_poly_vol_area", [i64, i64, i64, i64], [i64],
      vkceAccumulatePolyVolAreaSpec, false⟩) (by simp [vkceSpecs]) rfl
  have hMemFn : brep_vkce_accumulate_poly_vol_area ∈ brepVKernelCurvedEvalMod.fns := by
    simp [brepVKernelCurvedEvalMod, brepVKernelCurvedEval_fns]
  refine ⟨brep_vkce_accumulate_poly_vol_area.body, hMemFn, ?_⟩
  apply vkce_fn_wp hMemFn
  apply hHas (pTris, nTris, resetAcc, pAcc, ()) m _ (fun _ _ _ _ => False)
  dsimp only [vkceAccumulatePolyVolAreaSpec]
  rw [ite_eq_right (by rintro (h | h); exact hNe.1 h; exact hNe.2 h),
      ite_eq_right (by omega)]
  refine ⟨tris, acc0, R, mR, hRmR, hLen, hTrisRo, hMem, ?_⟩
  by_cases hCap : resetAcc.toNat = 0 ∧
      (vkceMaxTris < acc0.nTris ∨ vkceMaxTris < acc0.nTris + tris.length)
  · rw [ite_eq_left hCap]
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd hCap h.1, fun h => absurd hCap h.1⟩
  · rw [ite_eq_right hCap]
    by_cases hOk : (resetAcc.toNat = 0 → VkceAccInRange acc0) ∧ (∀ t ∈ tris, VkceTri3Valid t)
    · refine Or.inl ⟨hOk.1, hOk.2, fun m' hm' => ?_⟩
      exact ⟨fun h => absurd h hCap, fun _ => ⟨rfl, hm'⟩, fun h => absurd ⟨hCap, hOk.1, hOk.2⟩ h.2⟩
    · refine Or.inr ⟨hOk, ?_⟩
      exact ⟨fun h => absurd h hCap, fun h => absurd ⟨h.2.1, h.2.2⟩ hOk, fun _ => ⟨rfl, rfl⟩⟩

/-- 6. Full pointer-graph `NativeSpec` for `brep_vkce_merge_shell_vol_bounds`. -/
theorem vkceMergeShellVolBounds_nativeSpec
    {pShells nShells pOut : BitVec 64} {shells : List VkceShellDescModel}
    {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hNe : pShells ≠ 0#64 ∧ pOut ≠ 0#64)
    (hnSh : 1 ≤ nShells.toNat ∧ nShells.toNat ≤ vkceMaxShells)
    (hRmR : R mR) (hLen : shells.length = nShells.toNat)
    (hShRo : VkceShellDescRoArrayAt pShells shells mR)
    (hMem : (VkceWord64Slots pOut 18 ⋆ Eq mR) m) :
    brepVKernelCurvedEvalUnit.nativeSpec "brep_vkce_merge_shell_vol_bounds"
      vkceMergeShellVolBoundsNativeArgs (pShells, nShells, pOut, ()) m
      (fun rets m' =>
        let (rc, res) := vkceMergeShellsEval shells
        (rc = vkceOk → rets.1 = 1#64 ∧ (VkceMergedSolidAt pOut res ⋆ R) m') ∧
        (rc ≠ vkceOk → rets.1 = BitVec.ofNat 64 rc ∧ m' = m)) X := by
  have hHas : brepVKernelCurvedEvalEnv.Has "brep_vkce_merge_shell_vol_bounds"
      vkceMergeShellVolBoundsSpec :=
    vkce_env_has (e := ⟨"brep_vkce_merge_shell_vol_bounds", [i64, i64, i64], [i64],
      vkceMergeShellVolBoundsSpec, false⟩) (by simp [vkceSpecs]) rfl
  have hMemFn : brep_vkce_merge_shell_vol_bounds ∈ brepVKernelCurvedEvalMod.fns := by
    simp [brepVKernelCurvedEvalMod, brepVKernelCurvedEval_fns]
  refine ⟨brep_vkce_merge_shell_vol_bounds.body, hMemFn, ?_⟩
  apply vkce_fn_wp hMemFn
  apply hHas (pShells, nShells, pOut, ()) m _ (fun _ _ _ _ => False)
  dsimp only [vkceMergeShellVolBoundsSpec]
  rw [ite_eq_right (by rintro (h | h); exact hNe.1 h; exact hNe.2 h),
      ite_eq_right (by omega)]
  refine ⟨shells, R, mR, hRmR, hLen, hShRo, hMem, ?_⟩
  split
  · rename_i hOk; intro m' hm'; exact ⟨fun _ => ⟨rfl, hm'⟩, fun h => absurd hOk h⟩
  · rename_i hNeOk; exact ⟨fun h => absurd h hNeOk, fun _ => ⟨rfl, rfl⟩⟩

/-! ## 3. Concrete Non-Vacuous Hollow-Box (`BREP_WITH_VOIDS`) Witness (`400` B) -/

theorem witVkceHollowBoxPayload_length : witVkceHollowBoxPayload.length = 400 := by
  simp only [witVkceHollowBoxPayload, witVkceHollowBoxShells, vkceEncShellDesc,
    List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    vkce_flatMap_encU64_len, vkce_shellDescWords_len, List.length_replicate]

/-- Concrete position-independent 400-byte payload `witVkceHollowBoxPayload` satisfies
`brepVKernelCurvedEvalUnit.nativeSpec` for `brep_vkce_merge_shell_vol_bounds`, returning
`rc = 1#64` AND writing `VkceMergedSolidAt (base + 256#64) res` with exact hollow-box
(`[0, 10]^3 \ [2, 8]^3`) signed volume `6 * V = 4704 > 0`, surface area `2 * Area = 1632`,
`nOuter = 1`, `nCavity = 1`, and tight AABB `[0, 10]^3`! -/
theorem witVkceMergeShellVolBounds_nativeSpec_ok (base : BitVec 64)
    (hNe : base ≠ 0#64 ∧ base + 256#64 ≠ 0#64) :
    brepVKernelCurvedEvalUnit.nativeSpec "brep_vkce_merge_shell_vol_bounds"
      vkceMergeShellVolBoundsNativeArgs (base, 2#64, base + 256#64, ())
      (witVkceHollowBoxPayload.At base)
      (fun rets m' =>
        let res := (vkceMergeShellsEval witVkceHollowBoxShells).2
        rets.1 = 1#64 ∧
        (VkceMergedSolidAt (base + 256#64) res ⋆ fun _ => True) m' ∧
        vkabI128Val res.totalVol6 = 4704 ∧ 0 < vkabI128Val res.totalVol6 ∧
        vkabI128Val res.totalArea2Lo = 1632 ∧ vkabI128Val res.totalArea2Hi = 1632 ∧
        res.minX = 0 ∧ res.minY = 0 ∧ res.minZ = 0 ∧
        res.maxX = 10 ∧ res.maxY = 10 ∧ res.maxZ = 10 ∧
        res.nOuter = 1 ∧ res.nCavity = 1)
      (fun _ _ _ _ => False) := by
  let s0 := witVkceHollowBoxShells[0]'(by simp [witVkceHollowBoxShells])
  let s1 := witVkceHollowBoxShells[1]'(by simp [witVkceHollowBoxShells])
  let b0 := vkceEncShellDesc s0
  let b1 := vkceEncShellDesc s1
  let bOut := (List.replicate 18 (0#64)).flatMap vkceEncU64
  have hL0 : b0.length = 128 := by
    simp only [b0, vkceEncShellDesc, vkce_flatMap_encU64_len, vkce_shellDescWords_len]
  have hL1 : b1.length = 128 := by
    simp only [b1, vkceEncShellDesc, vkce_flatMap_encU64_len, vkce_shellDescWords_len]
  have hLO : bOut.length = 144 := by
    simp only [bOut, vkce_flatMap_encU64_len, List.length_replicate]
  have hPayEq : witVkceHollowBoxPayload = (b0 ++ b1) ++ bOut := by
    simp [witVkceHollowBoxPayload, witVkceHollowBoxShells, b0, b1, bOut, s0, s1]
  have hSep : ((Eq (b0.At base) ⋆ Eq (b1.At (base + 128#64))) ⋆ Eq (bOut.At (base + 256#64)))
      (witVkceHollowBoxPayload.At base) := by
    have h0 : Eq (witVkceHollowBoxPayload.At base) (witVkceHollowBoxPayload.At base) := rfl
    have hA := Mem.At_append_sep (b0 ++ b1) bOut base (by simp [hL0, hL1, hLO])
    have hB := Mem.At_append_sep b0 b1 base (by simp [hL0, hL1])
    simp only [List.length_append, hL0, hL1] at hA hB
    rw [hPayEq, hA, hB] at h0; exact h0
  obtain ⟨mRo, mOut, hu, hdj, hRoM, hOutM⟩ := sep_iff.mp hSep
  have hShRo : VkceShellDescRoArrayAt base witVkceHollowBoxShells mRo := by
    intro k hk
    have hk2 : k < 2 := by simpa [witVkceHollowBoxShells] using hk
    match k with
    | 0 =>
      simpa [witVkceHollowBoxShells, s0] using vkce_encShellDesc_roAt (sh := s0)
        (by simp [s0, witVkceHollowBoxShells, vkabI128OfInt, vkceInI64]) hRoM
    | 1 =>
      simpa [witVkceHollowBoxShells, s1] using vkce_encShellDesc_roAt (sh := s1)
        (by simp [s1, witVkceHollowBoxShells, vkabI128OfInt, vkceInI64]) (fperm% hRoM)
  have hOutSlots : (VkceWord64Slots (base + 256#64) 18 ⋆ Eq mRo)
      (witVkceHollowBoxPayload.At base) := by
    have hArr : (array64 (base + 256#64) (List.replicate 18 (0#64)) ⋆ Eq mRo)
        (witVkceHollowBoxPayload.At base) := by
      have hE := vkce_encU64_list_at (base + 256#64) (List.replicate 18 (0#64)) (by simp)
      have hS0 : (Eq mRo ⋆ Eq (bOut.At (base + 256#64))) (witVkceHollowBoxPayload.At base) :=
        sep_iff.mpr ⟨mRo, mOut, hu, hdj, rfl, hOutM⟩
      have hS : (Eq (bOut.At (base + 256#64)) ⋆ Eq mRo)
          (witVkceHollowBoxPayload.At base) := by fperm hS0
      rw [show bOut = (List.replicate 18 (0#64)).flatMap vkceEncU64 from rfl, hE] at hS
      exact hS
    simpa only [List.length_replicate] using vkce_array64_to_word64Slots hArr
  have hWit := vkce_merge_shell_vol_bounds_sound.2.1
  obtain ⟨body, hMemFn, hWp⟩ := vkceMergeShellVolBounds_nativeSpec (nShells := 2#64)
    (R := fun _ => True) (X := fun _ _ _ _ => False) hNe (by simp [vkceMaxShells]) trivial
    (by simp [witVkceHollowBoxShells]) hShRo hOutSlots
  refine ⟨body, hMemFn, wp_mono (fun rets m' h => ?_) (fun _ _ _ _ h => h) _ _ hWp⟩
  obtain ⟨hRc, hOutM'⟩ := h.1 hWit.1
  exact ⟨hRc, hOutM', hWit.2.1, hWit.2.2.1, hWit.2.2.2.2.2.1, hWit.2.2.2.2.2.2.1,
    hWit.2.2.2.2.2.2.2.1, hWit.2.2.2.2.2.2.2.2.1, hWit.2.2.2.2.2.2.2.2.2.1,
    hWit.2.2.2.2.2.2.2.2.2.2.1, hWit.2.2.2.2.2.2.2.2.2.2.2.1, hWit.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hWit.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hWit.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

#assert_std3 vkceArrangeUv2d_nativeSpec
#assert_std3 vkceUvPointWinding_nativeSpec
#assert_std3 vkceCheckSurf_nativeSpec
#assert_std3 vkceCertifySsiMonotoneChain_nativeSpec
#assert_std3 vkceAccumulatePolyVolArea_nativeSpec
#assert_std3 vkceMergeShellVolBounds_nativeSpec
#assert_std3 witVkceHollowBoxPayload_length
#assert_std3 witVkceMergeShellVolBounds_nativeSpec_ok

end

end LeanQbe.T.Examples.BRep.Proofs
