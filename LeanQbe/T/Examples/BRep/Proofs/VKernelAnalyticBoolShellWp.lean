/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolGradWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolClassWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolJetWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolFastWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolCadWp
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
# FrameCalc V2.10 Shell Loop & Watertightness Validator WP Proofs (`21a`, `21b`, `22`)
  (`BRep/Proofs/VKernelAnalyticBoolShellWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) WP proofs for:
21a. `vkab_check_shell_he_loops_wp`
21b. `vkab_check_shell_loops_wp`
22.  `vkab_check_shell_watertight_wp`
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
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Fold, Filter, Walk, BitVec, & `VkabShellLoopsOk` Helpers -/

private theorem vkab_foldl_take_step {α : Type} (xs : List α) (f : α → Nat) {i : Nat}
    (hi : i < xs.length) :
    (xs.take (i + 1)).foldl (fun a x => a + f x) 0 =
      (xs.take i).foldl (fun a x => a + f x) 0 + f (xs[i]'hi) := by
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem vkab_filter_range_step (p : Nat → Bool) (k : Nat) :
    ((List.range (k + 1)).filter p).length =
      ((List.range k).filter p).length + (if p k = true then 1 else 0) := by
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : p k <;> simp [h]

private theorem vkab_getD_eq {α : Type} [Inhabited α] (xs : List α) {i : Nat}
    (hi : i < xs.length) : xs.getD i default = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem vkab_bv64_eq_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h; rwa [vkab_bv64_ofNat_toNat ha, vkab_bv64_ofNat_toNat hb] at this

private theorem vkab_u32_eq_bv64 {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 32)
    (h : BitVec.setWidth 64 (BitVec.ofNat 32 a) = b) : a = b.toNat := by
  have := congrArg BitVec.toNat h; rwa [vkab_bv32_zext64_toNat _ ha] at this

private theorem vkab_u32_ne_bv64 {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 32)
    (h : BitVec.setWidth 64 (BitVec.ofNat 32 a) ≠ b) : a ≠ b.toNat :=
  fun heq => h (by apply BitVec.eq_of_toNat_eq; rw [vkab_bv32_zext64_toNat _ ha, heq])

private theorem vkab_u32_eq_nat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 64)
    (h : BitVec.setWidth 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [vkab_bv32_zext64_toNat _ ha, vkab_bv64_ofNat_toNat hb] at this

private theorem vkab_u32_ne_nat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 64)
    (h : BitVec.setWidth 64 (BitVec.ofNat 32 a) ≠ BitVec.ofNat 64 b) : a ≠ b :=
  fun heq => h (by apply BitVec.eq_of_toNat_eq; rw [vkab_bv32_zext64_toNat _ ha,
    vkab_bv64_ofNat_toNat hb, heq])

private theorem vkab_u32_eq_u32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : BitVec.setWidth 64 (BitVec.ofNat 32 a) = BitVec.setWidth 64 (BitVec.ofNat 32 b)) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [vkab_bv32_zext64_toNat _ ha, vkab_bv32_zext64_toNat _ hb] at this

private theorem vkab_u32_ne_u32 {a b : Nat}
    (h : BitVec.setWidth 64 (BitVec.ofNat 32 a) ≠ BitVec.setWidth 64 (BitVec.ofNat 32 b)) :
    a ≠ b := fun heq => h (by rw [heq])

private theorem vkab_u32_le_nat {a b : Nat} (ha : a < 2 ^ 32)
    (h : (BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat ≤ b) : a ≤ b := by
  rwa [vkab_bv32_zext64_toNat _ ha] at h

private theorem vkab_u32_gt_nat {a b : Nat} (ha : a < 2 ^ 32)
    (h : b < (BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat) : b < a := by
  rwa [vkab_bv32_zext64_toNat _ ha] at h

private theorem vkab_u32_pos {a : Nat}
    (h : BitVec.setWidth 64 (BitVec.ofNat 32 a) ≠ 0#64) : 0 < a :=
  Classical.byContradiction fun h0 => h (by rw [show a = 0 by omega]; rfl)

private theorem vkab_bv64_gt_nat {a b : Nat} (ha : a < 2 ^ 64)
    (h : b < (BitVec.ofNat 64 a).toNat) : b < a := by rwa [vkab_bv64_ofNat_toNat ha] at h

private theorem vkab_bv64_lt_bv {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat) : a < b := by
  rwa [vkab_bv64_ofNat_toNat ha, vkab_bv64_ofNat_toNat hb] at h

private theorem vkab_u32_sub_fit {st cnt tot : Nat} (hst : st < 2 ^ 32) (hcnt : cnt < 2 ^ 32)
    (htot : tot < 2 ^ 64) (hle : st ≤ tot) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 cnt)).toNat ≤
      (BitVec.ofNat 64 tot - BitVec.setWidth 64 (BitVec.ofNat 32 st)).toNat ↔
    st + cnt ≤ tot := by
  have hL : (BitVec.setWidth 64 (BitVec.ofNat 32 st)).toNat ≤ (BitVec.ofNat 64 tot).toNat := by
    rw [vkab_bv32_zext64_toNat _ hst, vkab_bv64_ofNat_toNat htot]; exact hle
  rw [vkab_bv32_zext64_toNat _ hcnt, vkab_bv64_sub_toNat hL, vkab_bv64_ofNat_toNat htot,
    vkab_bv32_zext64_toNat _ hst]; omega

private theorem vkab_u64_sub_fit {st cnt tot : Nat} (hst : st < 2 ^ 64) (hcnt : cnt < 2 ^ 64)
    (htot : tot < 2 ^ 64) (hle : st ≤ tot) :
    (BitVec.ofNat 64 cnt).toNat ≤ (BitVec.ofNat 64 tot - BitVec.ofNat 64 st).toNat ↔
    st + cnt ≤ tot := by
  have hL : (BitVec.ofNat 64 st).toNat ≤ (BitVec.ofNat 64 tot).toNat := by
    rw [vkab_bv64_ofNat_toNat hst, vkab_bv64_ofNat_toNat htot]; exact hle
  rw [vkab_bv64_ofNat_toNat hcnt, vkab_bv64_sub_toNat hL, vkab_bv64_ofNat_toNat htot,
    vkab_bv64_ofNat_toNat hst]; omega

private theorem vkab_bv64_mul2_eq {nh ne : Nat} (hnh : nh < 2 ^ 64) (hne : ne ≤ 16384) :
    BitVec.ofNat 64 nh = BitVec.ofNat 64 ne * 2#64 ↔ nh = ne * 2 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    rw [vkab_bv64_ofNat_toNat hnh, BitVec.toNat_mul, vkab_bv64_ofNat_toNat (by omega),
      show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)] at this; exact this
  · intro h; apply BitVec.eq_of_toNat_eq
    rw [vkab_bv64_ofNat_toNat hnh, BitVec.toNat_mul, vkab_bv64_ofNat_toNat (by omega),
      show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega), h]

private theorem vkab_shell_he_end_nz (eds : List VkabStepEdgeModel) (he : VkabStepHeModel)
    (hE : he.geomEdgeId < eds.length) (hNz : he.sense ≠ 0) :
    vkabHeEndVert eds he = (eds[he.geomEdgeId]'hE).vEnd := by
  unfold vkabHeEndVert; rw [vkab_getD_eq eds hE]; simp [hNz]

private theorem vkab_shell_he_end_z (eds : List VkabStepEdgeModel) (he : VkabStepHeModel)
    (hE : he.geomEdgeId < eds.length) (hZ : he.sense = 0) :
    vkabHeEndVert eds he = (eds[he.geomEdgeId]'hE).vStart := by
  unfold vkabHeEndVert; rw [vkab_getD_eq eds hE]; simp [hZ]

private theorem vkab_shell_he_start_nz (eds : List VkabStepEdgeModel) (he : VkabStepHeModel)
    (hE : he.geomEdgeId < eds.length) (hNz : he.sense ≠ 0) :
    vkabHeStartVert eds he = (eds[he.geomEdgeId]'hE).vStart := by
  unfold vkabHeStartVert; rw [vkab_getD_eq eds hE]; simp [hNz]

private theorem vkab_shell_he_start_z (eds : List VkabStepEdgeModel) (he : VkabStepHeModel)
    (hE : he.geomEdgeId < eds.length) (hZ : he.sense = 0) :
    vkabHeStartVert eds he = (eds[he.geomEdgeId]'hE).vEnd := by
  unfold vkabHeStartVert; rw [vkab_getD_eq eds hE]; simp [hZ]

private theorem vkab_u32_bad_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 64)
    (hGe : (BitVec.ofNat 64 b).toNat ≤ (BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat) :
    ¬ (a < b) := by
  rw [vkab_bv32_zext64_toNat _ ha, vkab_bv64_ofNat_toNat hb] at hGe; exact Nat.not_lt.mpr hGe

private theorem vkab_u32_bad_le {a b : Nat} (ha : a < 2 ^ 32)
    (hGt : b < (BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat) : ¬ (a ≤ b) :=
  Nat.not_le.mpr (vkab_u32_gt_nat ha hGt)

private theorem vkab_u32_bad_pos {a : Nat} (ha : a < 2 ^ 32)
    (hEq0 : BitVec.setWidth 64 (BitVec.ofNat 32 a) = 0#64) : ¬ (0 < a) := by
  have h := vkab_u32_eq_nat ha (by decide) hEq0; rw [h]; exact Nat.lt_irrefl 0

private theorem vkab_u32_bad_sub {st cnt tot : Nat} (hst : st < 2 ^ 32) (hcnt : cnt < 2 ^ 32)
    (htot : tot < 2 ^ 64) (hle : st ≤ tot)
    (hGt : (BitVec.ofNat 64 tot - BitVec.setWidth 64 (BitVec.ofNat 32 st)).toNat <
      (BitVec.setWidth 64 (BitVec.ofNat 32 cnt)).toNat) : ¬ (st + cnt ≤ tot) :=
  fun h1 => Nat.not_le.mpr hGt ((vkab_u32_sub_fit hst hcnt htot hle).mpr h1)

private theorem vkab_u64_bad_sub {st cnt tot : Nat} (hst : st < 2 ^ 64) (hcnt : cnt < 2 ^ 64)
    (htot : tot < 2 ^ 64) (hle : st ≤ tot)
    (hGt : (BitVec.ofNat 64 tot - BitVec.ofNat 64 st).toNat < (BitVec.ofNat 64 cnt).toNat) :
    ¬ (st + cnt ≤ tot) :=
  fun h1 => Nat.not_le.mpr hGt ((vkab_u64_sub_fit hst hcnt htot hle).mpr h1)

private def VkabSolEntryOk (sh : VkabShellModel) (si : Nat) (s : VkabStepSolidModel) : Prop :=
  s.solidId = si ∧ 0 < s.shellCnt ∧
  s.shellStart = (sh.solids.take si).foldl (fun a x => a + x.shellCnt) 0 ∧
  s.shellStart + s.shellCnt ≤ sh.hdr.nShells ∧
  (sh.shells.getD s.shellStart default).solidId = si ∧
  (sh.shells.getD s.shellStart default).isVoid = 0 ∧
  ∀ k, 1 ≤ k → k < s.shellCnt →
    (sh.shells.getD (s.shellStart + k) default).solidId = si ∧
    (sh.shells.getD (s.shellStart + k) default).isVoid = 1

private def VkabShEntryOk (sh : VkabShellModel) (si : Nat) (sc : VkabStepShellModel) : Prop :=
  sc.shellId = si ∧ 0 < sc.faceCnt ∧
  sc.faceStart = (sh.shells.take si).foldl (fun a x => a + x.faceCnt) 0 ∧
  sc.faceStart + sc.faceCnt ≤ sh.hdr.nFaces ∧
  ∀ k, k < sc.faceCnt → (sh.faces.getD (sc.faceStart + k) default).shellId = si

private def VkabFcEntryOk (sh : VkabShellModel) (fi : Nat) (fc : VkabFaceModel) : Prop :=
  fc.faceId = fi ∧ fc.surfId < sh.hdr.nSurfs ∧ fc.orient ≤ 1 ∧ 0 < fc.loopCnt ∧
  fc.loopStart = (sh.faces.take fi).foldl (fun a x => a + x.loopCnt) 0 ∧
  fc.loopStart + fc.loopCnt ≤ sh.hdr.nLoops ∧
  (((List.range fc.loopCnt).filter fun k =>
    (sh.loops.getD (fc.loopStart + k) default).isOuter == 1).length ≤ 1) ∧
  ∀ k, k < fc.loopCnt →
    (sh.loops.getD (fc.loopStart + k) default).faceId = fi ∧
    (sh.loops.getD (fc.loopStart + k) default).isOuter ≤ 1

private def VkabLpStepOk (sh : VkabShellModel) (li : Nat) (lp : VkabStepLoopModel)
    (k : Nat) : Prop :=
  let cur := vkabWalkHeNext sh.hes lp.heStart k
  let he := sh.hes.getD cur default
  let nx := sh.hes.getD he.next default
  lp.heStart ≤ cur ∧ cur < lp.heStart + lp.heCnt ∧ (0 < k → cur ≠ lp.heStart) ∧
  he.next < sh.hdr.nHes ∧ he.prev < sh.hdr.nHes ∧ he.loopId = li ∧
  he.shellId = (sh.faces.getD lp.faceId default).shellId ∧
  nx.prev = cur ∧ (sh.hes.getD he.prev default).next = cur ∧
  he.geomEdgeId < sh.hdr.nEdges ∧ nx.geomEdgeId < sh.hdr.nEdges ∧
  he.sense ≤ 1 ∧ nx.sense ≤ 1 ∧ vkabHeEndVert sh.edges he = vkabHeStartVert sh.edges nx

private def VkabLpEntryOk (sh : VkabShellModel) (li : Nat) (lp : VkabStepLoopModel) : Prop :=
  0 < lp.heCnt ∧ lp.heStart = (sh.loops.take li).foldl (fun a x => a + x.heCnt) 0 ∧
  lp.heStart + lp.heCnt ≤ sh.hdr.nHes ∧ lp.faceId < sh.hdr.nFaces ∧
  vkabWalkHeNext sh.hes lp.heStart lp.heCnt = lp.heStart ∧
  ∀ k, k < lp.heCnt → VkabLpStepOk sh li lp k

private structure VkabHdrProj (sh : VkabShellModel) : Prop where
  nvPos   : 0 < sh.hdr.nVerts
  nvMax   : sh.hdr.nVerts ≤ vkabMaxCount
  lv      : sh.verts.length = sh.hdr.nVerts
  nsPos   : 0 < sh.hdr.nSurfs
  nsMax   : sh.hdr.nSurfs ≤ vkabMaxCount
  ls      : sh.surfs.length = sh.hdr.nSurfs
  ncMax   : sh.hdr.nCtrlPts ≤ vkabMaxCount
  lc      : sh.ctrlPts.length = sh.hdr.nCtrlPts
  nkMax   : sh.hdr.nKnots ≤ vkabMaxCount
  lk      : sh.knots.length = sh.hdr.nKnots
  np2Max  : sh.hdr.nPcurvePts ≤ vkabMaxCount
  lp2     : sh.pcurvePts.length = sh.hdr.nPcurvePts
  npcMax  : sh.hdr.nPcurves ≤ vkabMaxCount
  lpc     : sh.pcurves.length = sh.hdr.nPcurves
  nePos   : 0 < sh.hdr.nEdges
  neMax   : sh.hdr.nEdges ≤ vkabMaxCount
  le      : sh.edges.length = sh.hdr.nEdges
  nhPos   : 0 < sh.hdr.nHes
  nhMax   : sh.hdr.nHes ≤ vkabMaxCount
  nh2e    : sh.hdr.nHes = sh.hdr.nEdges * 2
  lh      : sh.hes.length = sh.hdr.nHes
  nlPos   : 0 < sh.hdr.nLoops
  nlMax   : sh.hdr.nLoops ≤ vkabMaxCount
  ll      : sh.loops.length = sh.hdr.nLoops
  nfPos   : 0 < sh.hdr.nFaces
  nfMax   : sh.hdr.nFaces ≤ vkabMaxCount
  lf      : sh.faces.length = sh.hdr.nFaces
  nshPos  : 0 < sh.hdr.nShells
  nshMax  : sh.hdr.nShells ≤ vkabMaxCount
  lsh     : sh.shells.length = sh.hdr.nShells
  nsolPos : 0 < sh.hdr.nSolids
  nsolMax : sh.hdr.nSolids ≤ vkabMaxCount
  lsol    : sh.solids.length = sh.hdr.nSolids
  csPos   : 1 ≤ sh.hdr.coordScale
  csMax   : sh.hdr.coordScale ≤ vkabMaxScaleMul

private theorem vkab_loopsOk_unpack {sh : VkabShellModel} (h : VkabShellLoopsOk sh) :
    VkabHdrProj sh ∧
    (sh.solids.foldl (fun a x => a + x.shellCnt) 0 = sh.hdr.nShells) ∧
    (sh.shells.foldl (fun a x => a + x.faceCnt) 0 = sh.hdr.nFaces) ∧
    (∀ (sol : Nat) (hsol : sol < sh.solids.length), VkabSolEntryOk sh sol (sh.solids[sol]'hsol)) ∧
    (∀ (si : Nat) (hsi : si < sh.shells.length), VkabShEntryOk sh si (sh.shells[si]'hsi)) ∧
    VkabShellFacesLoopsOk sh := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
    s1, s2, s3, s4, p1, p2, p3, p4⟩
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35⟩,
    s1, s2, p1, p2, s3, s4, p3, p4⟩

private theorem vkab_loopsOk_pack {sh : VkabShellModel} (h0 : VkabHdrProj sh)
    (s1 : sh.solids.foldl (fun a x => a + x.shellCnt) 0 = sh.hdr.nShells)
    (s2 : sh.shells.foldl (fun a x => a + x.faceCnt) 0 = sh.hdr.nFaces)
    (p1 : ∀ (sol : Nat) (hsol : sol < sh.solids.length),
      VkabSolEntryOk sh sol (sh.solids[sol]'hsol))
    (p2 : ∀ (si : Nat) (hsi : si < sh.shells.length),
      VkabShEntryOk sh si (sh.shells[si]'hsi))
    (hFL : VkabShellFacesLoopsOk sh) : VkabShellLoopsOk sh := by
  rcases h0 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35⟩
  rcases hFL with ⟨s3, s4, p3, p4⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
    s1, s2, s3, s4, p1, p2, p3, p4⟩

private theorem vkab_sum_ne_fail {α : Type} {xs : List α} {f : α → Nat} {tot : Nat}
    {sumBv iBv : BitVec 64} (htot : tot < 2 ^ 64) (hi : iBv.toNat = xs.length)
    (hEq : sumBv.toNat = (xs.take iBv.toNat).foldl (fun a x => a + f x) 0)
    (hNe : sumBv ≠ BitVec.ofNat 64 tot) :
    xs.foldl (fun a x => a + f x) 0 ≠ tot := fun h => by
  rw [hi, List.take_of_length_le (Nat.le_refl _)] at hEq
  exact hNe (BitVec.eq_of_toNat_eq (by rw [hEq, vkab_bv64_ofNat_toNat htot, h]))

private theorem vkab_sum_eq_ok {α : Type} {xs : List α} {f : α → Nat} {tot : Nat}
    {sumBv iBv : BitVec 64} (htot : tot < 2 ^ 64) (hi : iBv.toNat = xs.length)
    (hEq : sumBv.toNat = (xs.take iBv.toNat).foldl (fun a x => a + f x) 0)
    (hEnd : sumBv = BitVec.ofNat 64 tot) :
    xs.foldl (fun a x => a + f x) 0 = tot := by
  rw [hi, List.take_of_length_le (Nat.le_refl _)] at hEq
  have := congrArg BitVec.toNat hEnd; rw [vkab_bv64_ofNat_toNat htot] at this; omega

private theorem vkab_bad_pos {n : Nat} (hn : n < 2 ^ 64) (h0 : BitVec.ofNat 64 n = 0#64) :
    ¬ (0 < n) := by have := vkab_bv64_eq_nat hn (by decide) h0; omega

private theorem vkab_bad_max {n m : Nat} (hn : n < 2 ^ 64) (h0 : m < (BitVec.ofNat 64 n).toNat) :
    ¬ (n ≤ m) := by have := vkab_bv64_gt_nat hn h0; omega

private theorem vkab_bad_cap {c n : Nat} (hc : c < 2 ^ 64) (hn : n < 2 ^ 64)
    (h0 : (BitVec.ofNat 64 c).toNat < (BitVec.ofNat 64 n).toNat) : ¬ (n ≤ c) := by
  have := vkab_bv64_lt_bv hc hn h0; omega

private theorem vkab_prefix_step {α : Type} {xs : List α} {P : Nat → α → Prop} {i : Nat}
    (hi : i < xs.length) (hPrev : ∀ (k : Nat) (hk : k < i), P k (xs[k]'(by omega)))
    (hCur : P i (xs[i]'hi)) : ∀ (k : Nat) (hk : k < i + 1), P k (xs[k]'(by omega)) := by
  intro k hk; by_cases hki : k = i
  · subst hki; exact hCur
  · exact hPrev k (by omega)

private theorem vkab_u32_add_toNat {sumBv : BitVec 64} {cnt : Nat} (hcnt : cnt < 2 ^ 32)
    (hlt : sumBv.toNat + cnt < 2 ^ 64) :
    (sumBv + BitVec.setWidth 64 (BitVec.ofNat 32 cnt)).toNat = sumBv.toNat + cnt := by
  rw [BitVec.toNat_add, vkab_bv32_zext64_toNat _ hcnt, Nat.mod_eq_of_lt hlt]

private theorem vkab_u32_idx_off (base : BitVec 64) {st : Nat} (k : BitVec 64) (stride : Nat)
    (hst : st < 2 ^ 32) (hlt : st + k.toNat < 2 ^ 64) :
    base + (BitVec.setWidth 64 (BitVec.ofNat 32 st) + k) * BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 (stride * (st + k.toNat)) := by
  rw [vkab_bv64_add_mul_off, vkab_bv32_zext64_toNat _ hst]
  rw [vkab_bv32_zext64_toNat _ hst]; exact hlt

private theorem vkab_u64_idx_off (base : BitVec 64) {st : Nat} (k : BitVec 64) (stride : Nat)
    (hst : st < 2 ^ 64) (hlt : st + k.toNat < 2 ^ 64) :
    base + (BitVec.ofNat 64 st + k) * BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 (stride * (st + k.toNat)) := by
  rw [vkab_bv64_add_mul_off, vkab_bv64_ofNat_toNat hst]
  rw [vkab_bv64_ofNat_toNat hst]; exact hlt

private theorem vkab_edge_verts_ro {p : BitVec 64} {ed : VkabStepEdgeModel} {m : Mem 64}
    (h : VkabStepEdgeRoAt p ed m) :
    ed.vStart < 2 ^ 32 ∧ ed.vEnd < 2 ^ 32 ∧
    loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 ed.vStart) ∧
    loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 ed.vEnd) := by
  rcases h with ⟨_, _, hVs, hVe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, lVs, lVe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨hVs, hVe, lVs, lVe⟩

private theorem vkab_edge_hes_ro {p : BitVec 64} {ed : VkabStepEdgeModel} {m : Mem 64}
    (h : VkabStepEdgeRoAt p ed m) :
    ed.hePos < 2 ^ 32 ∧ ed.heNeg < 2 ^ 32 ∧
    loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 ed.hePos) ∧
    loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 ed.heNeg) := by
  rcases h with ⟨_, _, _, _, hHp, hHn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, lHp, lHn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨hHp, hHn, lHp, lHn⟩

private theorem vkab_face_shell_ro {p : BitVec 64} {fc : VkabFaceModel} {m : Mem 64}
    (h : VkabFaceRoAt p fc m) :
    fc.shellId < 2 ^ 64 ∧ loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 fc.shellId) := by
  rcases h with ⟨_, hSh, _, _, _, _, _, _, _, lSh, _, _, _, _, _, _⟩; exact ⟨hSh, lSh⟩

private theorem vkab_he_nx_ro {p : BitVec 64} {he : VkabStepHeModel} {m : Mem 64}
    (h : VkabStepHeRoAt p he m) :
    he.geomEdgeId < 2 ^ 32 ∧ he.sense < 2 ^ 32 ∧ he.prev < 2 ^ 32 ∧
    loadVal m i32 p = some (BitVec.ofNat 32 he.geomEdgeId) ∧
    loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 he.sense) ∧
    loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 he.prev) := by
  rcases h with ⟨hE, hS, _, _, _, hPv, _, lE, lS, _, _, _, lPv, _⟩
  exact ⟨hE, hS, hPv, lE, lS, lPv⟩

private theorem vkab_he_pv_ro {p : BitVec 64} {he : VkabStepHeModel} {m : Mem 64}
    (h : VkabStepHeRoAt p he m) :
    he.next < 2 ^ 32 ∧ loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 he.next) := by
  rcases h with ⟨_, _, _, _, hNx, _, _, _, _, _, _, lNx, _, _⟩; exact ⟨hNx, lNx⟩

private theorem vkab_lp_step_build {sh : VkabShellModel} {lI cur end0 st1 : BitVec 64}
    {lpM : VkabStepLoopModel} {k : Nat} (hCurEq : cur.toNat = vkabWalkHeNext sh.hes lpM.heStart k)
    (hCurRange : lpM.heStart ≤ cur.toNat ∧ cur.toNat < lpM.heStart + lpM.heCnt)
    (hCurLtH : cur.toNat < sh.hes.length) (hNoEarly : 0 < k → cur.toNat ≠ lpM.heStart)
    (hNxN : (sh.hes[cur.toNat]'hCurLtH).next < sh.hes.length)
    (hPvN : (sh.hes[cur.toNat]'hCurLtH).prev < sh.hes.length) (hlh : sh.hes.length = sh.hdr.nHes)
    (hFidN : lpM.faceId < sh.faces.length) (hLp032 : (sh.hes[cur.toNat]'hCurLtH).loopId < 2 ^ 32)
    (hLpEq : BitVec.setWidth 64 (BitVec.ofNat 32 (sh.hes[cur.toNat]'hCurLtH).loopId) = lI)
    (hSh032 : (sh.hes[cur.toNat]'hCurLtH).shellId < 2 ^ 32)
    (hShExp64 : (sh.faces[lpM.faceId]'hFidN).shellId < 2 ^ 64)
    (hShEq : BitVec.setWidth 64 (BitVec.ofNat 32 (sh.hes[cur.toNat]'hCurLtH).shellId) =
      BitVec.ofNat 64 (sh.faces[lpM.faceId]'hFidN).shellId)
    (hNxPv32 : (sh.hes[(sh.hes[cur.toNat]'hCurLtH).next]'hNxN).prev < 2 ^ 32)
    (hNxPvEq : BitVec.setWidth 64
      (BitVec.ofNat 32 (sh.hes[(sh.hes[cur.toNat]'hCurLtH).next]'hNxN).prev) = cur)
    (hPvNx32 : (sh.hes[(sh.hes[cur.toNat]'hCurLtH).prev]'hPvN).next < 2 ^ 32)
    (hPvNxEq : BitVec.setWidth 64
      (BitVec.ofNat 32 (sh.hes[(sh.hes[cur.toNat]'hCurLtH).prev]'hPvN).next) = cur)
    (hE0N : (sh.hes[cur.toNat]'hCurLtH).geomEdgeId < sh.hdr.nEdges)
    (hE1N : (sh.hes[(sh.hes[cur.toNat]'hCurLtH).next]'hNxN).geomEdgeId < sh.hdr.nEdges)
    (hS01 : (sh.hes[cur.toNat]'hCurLtH).sense ≤ 1)
    (hS11 : (sh.hes[(sh.hes[cur.toNat]'hCurLtH).next]'hNxN).sense ≤ 1)
    (hEnd0Eq : end0.toNat = vkabHeEndVert sh.edges (sh.hes[cur.toNat]'hCurLtH))
    (hSt1Eq : st1.toNat = vkabHeStartVert sh.edges (sh.hes[(sh.hes[cur.toNat]'hCurLtH).next]'hNxN))
    (hEqV : end0 = st1) : VkabLpStepOk sh lI.toNat lpM k := by
  dsimp only [VkabLpStepOk]
  rw [← hCurEq, vkab_getD_eq sh.hes hCurLtH, vkab_getD_eq sh.hes hNxN,
    vkab_getD_eq sh.hes hPvN, vkab_getD_eq sh.faces hFidN]
  exact ⟨hCurRange.1, hCurRange.2, hNoEarly, by omega, by omega,
    vkab_u32_eq_bv64 hLp032 hLpEq, vkab_u32_eq_nat hSh032 hShExp64 hShEq,
    vkab_u32_eq_bv64 hNxPv32 hNxPvEq, vkab_u32_eq_bv64 hPvNx32 hPvNxEq, hE0N, hE1N,
    hS01, hS11, hEnd0Eq.symm.trans ((congrArg BitVec.toNat hEqV).trans hSt1Eq)⟩

/-! ## 2. Function `21a`: `brep_vkab_check_shell_he_loops_wp` -/

/-- 21a. `brep_vkab_check_shell_he_loops_wp` (face/loop partition & single-cycle helper). -/
public theorem vkab_check_shell_he_loops_wp (Γ : Env) :
    ∀ xs m Q X, vkabCheckShellHeLoopsSpec xs m Q X →
      Func.wp Γ brep_vkab_check_shell_he_loops.body xs m Q X := by
  dsimp [brep_vkab_check_shell_he_loops]
  rintro ⟨hdrPtr, bufsPtr, ⟨⟩⟩ m Q X
    ⟨sh, caps, hHdr, hBufs, hFit, hNsP, hNsM, hNeP, hNeM, hNhP, hNhM, hNlP, hNlM, hNfP, hNfM, hQ⟩
  unfold Func.wp brep_vkab_check_shell_he_loops_body
  have hHold : VkabHold (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ VkabShellFacesLoopsOk sh) → Q (rc, ()) m) := ⟨hQ⟩
  clear hQ
  have hF6 : VkabHold (¬ VkabShellFacesLoopsOk sh → Q (6#64, ()) m) := ⟨fun hNot =>
    hHold.val 6#64 (Or.inr rfl) ⟨(fun h => nomatch h), (fun h => absurd h hNot)⟩⟩
  rcases hHdr with ⟨_, hns, _, _, _, _, hne, hnh, hnl, hnf, _, _, _, _,
    _, lns, _, _, _, _, lne, lnh, lnl, lnf, _, _, _, _⟩
  rcases hBufs with ⟨_, _, _, _, _, _, ep, hp, lp, fp, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, lep, _, lhp, _, llp, _, lfp, _, _, _, _, _,
    hLens, _, _, _, _, _, _, hEds, hHes, hLps, hFcs, _, _⟩
  obtain ⟨_, _, _, _, _, _, hle, hlh, hll, hlf, _, _⟩ := hLens hFit
  have hNs16 : sh.hdr.nSurfs ≤ 16384 := hNsM
  have hNe16 : sh.hdr.nEdges ≤ 16384 := hNeM
  have hNh16 : sh.hdr.nHes ≤ 16384 := hNhM
  have hNl16 : sh.hdr.nLoops ≤ 16384 := hNlM
  have hNf16 : sh.hdr.nFaces ≤ 16384 := hNfM
  fsteps_straight; apply vkab_wp_load64 lns; fsteps_straight; apply vkab_wp_load64 lne
  fsteps_straight; apply vkab_wp_load64 lnh; fsteps_straight; apply vkab_wp_load64 lnl
  fsteps_straight; apply vkab_wp_load64 lnf; fsteps_straight; apply vkab_wp_load64 lfp
  fsteps_straight; apply vkab_wp_load64 llp; fsteps_straight; apply vkab_wp_load64 lhp
  fsteps_straight; apply vkab_wp_load64 lep; fsteps_straight
  floop_inv
    (inv := fun (sumL, fI, ()) ml =>
      m = ml ∧ ∃ (hFLe : fI.toNat ≤ sh.faces.length), sumL.toNat ≤ sh.hdr.nLoops ∧
        sumL.toNat = (sh.faces.take fI.toNat).foldl (fun a x => a + x.loopCnt) 0 ∧
        ∀ (fi : Nat) (hfi : fi < fI.toNat),
          VkabFcEntryOk sh fi (sh.faces[fi]'(Nat.lt_of_lt_of_le hfi hFLe)))
    (μ := fun (_, fI, ()) => sh.faces.length - fI.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, rfl, fun _ h => by simp at h⟩
  · rename_i ihF hFLe hSumLLe hSumLEq hFPrev
    fsteps_straight; fguard => hFLt hFDone
    · rw [vkab_bv64_ofNat_toNat hnf, ← hlf] at hFLt
      have hF1 := vkab_bv64_add1_toNat (x := fI) (by omega)
      rcases hFcs fI.toNat hFLt with
        ⟨hFid64, _, hSu64, hOr64, hLs64, hLc64, _, _, lFid, _, lSu, lOr, lLs, lLc, _, _⟩
      let fc := sh.faces[fI.toNat]'hFLt
      rw [← vkab_bv64_mul_off fp fI 64] at lFid lSu lOr lLs lLc
      fsteps_straight; apply vkab_wp_load64 lLs; fsteps_straight; apply vkab_wp_load64 lLc
      fsteps_straight; apply vkab_wp_load64 lFid; fsteps_straight; fguard => hNe hFidEq
      · exact hF6.val fun h => by
          have := (h.2.2.1 fI.toNat hFLt).1
          exact hNe (BitVec.eq_of_toNat_eq (by rw [vkab_bv64_ofNat_toNat hFid64, this]))
      fsteps_straight; apply vkab_wp_load64 lSu; fsteps_straight; fguard => hGe hSuLt
      · exact hF6.val fun h => by
          have := (h.2.2.1 fI.toNat hFLt).2.1
          rw [vkab_bv64_ofNat_toNat hSu64, vkab_bv64_ofNat_toNat hns] at hGe; omega
      fsteps_straight; apply vkab_wp_load64 lOr; fsteps_straight; fguard => hGt hOrLe
      · exact hF6.val fun h => vkab_bad_max hOr64 hGt (h.2.2.1 fI.toNat hFLt).2.2.1
      fsteps_straight; fguard => hEq0 hLcPos
      · exact hF6.val fun h => vkab_bad_pos hLc64 hEq0 (h.2.2.1 fI.toNat hFLt).2.2.2.1
      fsteps_straight; fguard => hNe hLsEq
      · exact hF6.val fun h => by
          have := (h.2.2.1 fI.toNat hFLt).2.2.2.2.1
          exact hNe (BitVec.eq_of_toNat_eq (by rw [vkab_bv64_ofNat_toNat hLs64, this, ← hSumLEq]))
      have hLsN : (sh.faces[fI.toNat]'hFLt).loopStart = sumL.toNat := by
        have := congrArg BitVec.toNat hLsEq; rwa [vkab_bv64_ofNat_toNat hLs64] at this
      have hLsLeNl : (sh.faces[fI.toNat]'hFLt).loopStart ≤ sh.hdr.nLoops := hLsN.symm ▸ hSumLLe
      fsteps_straight; fguard => hGt hLcFit
      · exact hF6.val fun h =>
          vkab_u64_bad_sub hLs64 hLc64 hnl hLsLeNl hGt (h.2.2.1 fI.toNat hFLt).2.2.2.2.2.1
      have hLcBd : (sh.faces[fI.toNat]'hFLt).loopStart + (sh.faces[fI.toNat]'hFLt).loopCnt ≤
          sh.hdr.nLoops := (vkab_u64_sub_fit hLs64 hLc64 hnl hLsLeNl).mp hLcFit
      fsteps_straight
      floop_inv
        (inv := fun (outCnt, k, ()) ml2 =>
          m = ml2 ∧ k.toNat ≤ (sh.faces[fI.toNat]'hFLt).loopCnt ∧
          outCnt.toNat = ((List.range k.toNat).filter fun j =>
            (sh.loops.getD ((sh.faces[fI.toNat]'hFLt).loopStart + j) default).isOuter == 1).length ∧
          ∀ j, j < k.toNat →
            (sh.loops.getD ((sh.faces[fI.toNat]'hFLt).loopStart + j) default).faceId = fI.toNat ∧
            (sh.loops.getD ((sh.faces[fI.toNat]'hFLt).loopStart + j) default).isOuter ≤ 1)
        (μ := fun (_, k, ()) => (sh.faces[fI.toNat]'hFLt).loopCnt - k.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, rfl, fun _ h => by simp at h⟩
      · rename_i ihK hkLe hOutEq hKPrev
        fsteps_straight; fguard => hkLt hkDone
        · rw [vkab_bv64_ofNat_toNat hLc64] at hkLt
          have hkInc := vkab_bv64_add1_toNat (x := k) (by omega)
          have hIdxLt : (sh.faces[fI.toNat]'hFLt).loopStart + k.toNat < sh.loops.length := by omega
          rcases hLps _ hIdxLt with ⟨_, _, hIo32, hLF32, _, _, lIo, lLF⟩
          rw [← vkab_u64_idx_off lp k 16 hLs64 (by omega)] at lIo lLF
          fsteps_straight; apply vkab_wp_load32 lIo; fsteps_straight; apply vkab_wp_load32 lLF
          fsteps_straight; fguard => hNe hLFEq
          · exact hF6.val fun h => by
              have := ((h.2.2.1 fI.toNat hFLt).2.2.2.2.2.2.2 k.toNat hkLt).1
              rw [vkab_getD_eq sh.loops hIdxLt] at this; exact vkab_u32_ne_bv64 hLF32 hNe this
          fsteps_straight; fguard => hGt hIoLe
          · exact hF6.val fun h => by
              have h1 := ((h.2.2.1 fI.toNat hFLt).2.2.2.2.2.2.2 k.toNat hkLt).2
              rw [vkab_getD_eq sh.loops hIdxLt] at h1; exact vkab_u32_bad_le hIo32 hGt h1
          have hIo1 := vkab_u32_le_nat hIo32 hIoLe
          have hOutLt : outCnt.toNat ≤ k.toNat := by
            rw [hOutEq]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
          have hOutInc := vkab_bv64_add1_toNat (x := outCnt) (by omega)
          apply wp_join_group (ts := [i64]) (P := fun (oc', ()) mx =>
            m = mx ∧ oc'.toNat = ((List.range (k.toNat + 1)).filter fun j =>
              (sh.loops.getD ((sh.faces[fI.toNat]'hFLt).loopStart + j) default).isOuter ==
                1).length)
          · rintro _Joc ⟨oc', ⟨⟩⟩ _ ⟨rfl, hOc'⟩; fsteps_straight; fjump
            · rw [show (k + 1).toNat = k.toNat + 1 from hkInc]; omega
            · rw [show (k + 1).toNat = k.toNat + 1 from hkInc]
              refine ⟨rfl, by omega, hOc', fun j hj => ?_⟩
              by_cases hjk : j = k.toNat
              · subst hjk; rw [vkab_getD_eq sh.loops hIdxLt]
                exact ⟨vkab_u32_eq_bv64 hLF32 hLFEq, hIo1⟩
              · exact hKPrev j (by omega)
          · intro _Joc _hJoc; fsteps_straight; fguard => hEq1 hNe1
            · have hIs1 := vkab_u32_eq_nat hIo32 (by decide) hEq1
              fsteps_straight; fjump; refine ⟨rfl, ?_⟩
              rw [show (outCnt + 1).toNat = outCnt.toNat + 1 from hOutInc, hOutEq,
                vkab_filter_range_step, vkab_getD_eq sh.loops hIdxLt, hIs1]; simp
            · have hIs0 := vkab_u32_ne_nat hIo32 (by decide) hNe1
              fsteps_straight; fjump; refine ⟨rfl, ?_⟩
              rw [hOutEq, vkab_filter_range_step, vkab_getD_eq sh.loops hIdxLt]; simp [hIs0]
        · rw [vkab_bv64_ofNat_toNat hLc64] at hkDone
          have hkEnd : k.toNat = (sh.faces[fI.toNat]'hFLt).loopCnt := by omega
          rw [hkEnd] at hOutEq; fsteps_straight; fguard => hGt1 hOutLe1
          · exact hF6.val fun h => by
              have : ((List.range (sh.faces[fI.toNat]'hFLt).loopCnt).filter fun k =>
                (sh.loops.getD ((sh.faces[fI.toNat]'hFLt).loopStart + k) default).isOuter ==
                  1).length ≤ 1 := (h.2.2.1 fI.toNat hFLt).2.2.2.2.2.2.1
              omega
          have hSumAdd : (sumL + BitVec.ofNat 64 (sh.faces[fI.toNat]'hFLt).loopCnt).toNat =
              sumL.toNat + (sh.faces[fI.toNat]'hFLt).loopCnt := by
            rw [BitVec.toNat_add, vkab_bv64_ofNat_toNat hLc64, Nat.mod_eq_of_lt (by omega)]
          fsteps_straight; fjump
          · rw [show (fI + 1).toNat = fI.toNat + 1 from hF1]; omega
          · rw [show (fI + 1).toNat = fI.toNat + 1 from hF1, hSumAdd,
              vkab_foldl_take_step sh.faces (·.loopCnt) hFLt, ← hSumLEq]
            have hFIdN : (sh.faces[fI.toNat]'hFLt).faceId = fI.toNat := by
              have := congrArg BitVec.toNat hFidEq; rwa [vkab_bv64_ofNat_toNat hFid64] at this
            exact ⟨rfl, by omega, by omega, rfl, vkab_prefix_step hFLt hFPrev
              ⟨hFIdN, vkab_bv64_lt_bv hSu64 hns hSuLt, vkab_nat_le_of_le hOr64 hOrLe,
                vkab_nat_pos_of_ne0 hLcPos, hLsN.trans hSumLEq, hLcBd, by omega,
                fun j hj => hKPrev j (by omega)⟩⟩
    · rw [vkab_bv64_ofNat_toNat hnf, ← hlf] at hFDone
      have hFEnd : fI.toNat = sh.faces.length := by omega
      fsteps_straight; fguard => hNe hSumLEnd
      · exact hF6.val fun h => vkab_sum_ne_fail hnl hFEnd hSumLEq hNe h.1
      have hFAll := vkab_sum_eq_ok hnl hFEnd hSumLEq hSumLEnd
      have hFAllOk : ∀ (fi : Nat) (hfi : fi < sh.faces.length),
          VkabFcEntryOk sh fi (sh.faces[fi]'hfi) := fun fi hfi => hFPrev fi (by omega)
      fsteps_straight
      floop_inv
        (inv := fun (sumH, lI, ()) ml =>
          m = ml ∧ ∃ (hLLe : lI.toNat ≤ sh.loops.length), sumH.toNat ≤ sh.hdr.nHes ∧
            sumH.toNat = (sh.loops.take lI.toNat).foldl (fun a x => a + x.heCnt) 0 ∧
            ∀ (li : Nat) (hli : li < lI.toNat),
              VkabLpEntryOk sh li (sh.loops[li]'(Nat.lt_of_lt_of_le hli hLLe)))
        (μ := fun (_, lI, ()) => sh.loops.length - lI.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, rfl, fun _ h => by simp at h⟩
      · rename_i ihL hLLe hSumHLe hSumHEq hLPrev
        fsteps_straight; fguard => hLLt hLDone
        · rw [vkab_bv64_ofNat_toNat hnl, ← hll] at hLLt
          have hL1 := vkab_bv64_add1_toNat (x := lI) (by omega)
          rcases hLps lI.toNat hLLt with ⟨hHs32, hHc32, _, hFid32, lHs, lHc, _, lLFid⟩
          rw [← vkab_bv64_mul_off lp lI 16] at lHs lHc lLFid
          fsteps_straight; apply vkab_wp_load32 lHs; fsteps_straight; apply vkab_wp_load32 lHc
          fsteps_straight; apply vkab_wp_load32 lLFid; fsteps_straight; fguard => hEq0 hHcPos
          · exact hF6.val fun h => vkab_u32_bad_pos hHc32 hEq0 (h.2.2.2 lI.toNat hLLt).1
          fsteps_straight; fguard => hNe hHsEq
          · exact hF6.val fun h =>
              vkab_u32_ne_bv64 hHs32 hNe ((h.2.2.2 lI.toNat hLLt).2.1.trans hSumHEq.symm)
          have hHsN := vkab_u32_eq_bv64 hHs32 hHsEq
          have hHsLeNh : (sh.loops[lI.toNat]'hLLt).heStart ≤ sh.hdr.nHes := hHsN.symm ▸ hSumHLe
          fsteps_straight; fguard => hGt hHcFit
          · exact hF6.val fun h =>
              vkab_u32_bad_sub hHs32 hHc32 hnh hHsLeNh hGt (h.2.2.2 lI.toNat hLLt).2.2.1
          fsteps_straight; fguard => hGe hFidLt
          · exact hF6.val fun h => vkab_u32_bad_lt hFid32 hnf hGe (h.2.2.2 lI.toNat hLLt).2.2.2.1
          have hHcBd : (sh.loops[lI.toNat]'hLLt).heStart + (sh.loops[lI.toNat]'hLLt).heCnt ≤
              sh.hdr.nHes := (vkab_u32_sub_fit hHs32 hHc32 hnh hHsLeNh).mp hHcFit
          have hFidN : (sh.loops[lI.toNat]'hLLt).faceId < sh.faces.length :=
            hlf.symm ▸ vkab_u32_lt_nat hFid32 hnf hFidLt
          obtain ⟨hShExp64, lShExp⟩ := vkab_face_shell_ro (hFcs _ hFidN)
          rw [← vkab_u32_mul_off fp (sh.loops[lI.toNat]'hLLt).faceId 64 hFid32] at lShExp
          fsteps_straight; apply vkab_wp_load64 lShExp; fsteps_straight
          floop_inv
            (inv := fun (cur, k, ()) ml2 =>
              m = ml2 ∧ k.toNat ≤ (sh.loops[lI.toNat]'hLLt).heCnt ∧
              cur.toNat = vkabWalkHeNext sh.hes (sh.loops[lI.toNat]'hLLt).heStart k.toNat ∧
              ∀ j, j < k.toNat → VkabLpStepOk sh lI.toNat (sh.loops[lI.toNat]'hLLt) j)
            (μ := fun (_, k, ()) => (sh.loops[lI.toNat]'hLLt).heCnt - k.toNat)
          · fjump; exact ⟨rfl, Nat.zero_le _, vkab_bv32_zext64_toNat _ hHs32,
              fun _ h => by simp at h⟩
          · rename_i ihK hkLe hCurEq hKPrev
            fsteps_straight; fguard => hkLt hkDone
            · rw [vkab_bv32_zext64_toNat _ hHc32] at hkLt
              have hkInc := vkab_bv64_add1_toNat (x := k) (by omega)
              have hFailK :
                  (VkabLpStepOk sh lI.toNat (sh.loops[lI.toNat]'hLLt) k.toNat → False) →
                  Q (6#64, ()) m :=
                fun hf => hF6.val (fun h => hf ((h.2.2.2 lI.toNat hLLt).2.2.2.2.2 k.toNat hkLt))
              fsteps_straight; fguard => hLtHs hGeHs
              · exact hFailK fun hs => by
                  have := hs.1; rw [vkab_bv32_zext64_toNat _ hHs32] at hLtHs; omega
              have hAddHsHc :
                  (BitVec.setWidth 64 (BitVec.ofNat 32 (sh.loops[lI.toNat]'hLLt).heStart) +
                   BitVec.setWidth 64 (BitVec.ofNat 32 (sh.loops[lI.toNat]'hLLt).heCnt)).toNat =
                  (sh.loops[lI.toNat]'hLLt).heStart + (sh.loops[lI.toNat]'hLLt).heCnt := by
                rw [BitVec.toNat_add, vkab_bv32_zext64_toNat _ hHs32,
                  vkab_bv32_zext64_toNat _ hHc32, Nat.mod_eq_of_lt (by omega)]
              fsteps_straight; fguard => hGeEnd hLtEnd
              · exact hFailK fun hs => by have := hs.2.1; rw [hAddHsHc] at hGeEnd; omega
              have hCurRange : (sh.loops[lI.toNat]'hLLt).heStart ≤ cur.toNat ∧
                  cur.toNat < (sh.loops[lI.toNat]'hLLt).heStart +
                    (sh.loops[lI.toNat]'hLLt).heCnt := by
                rw [vkab_bv32_zext64_toNat _ hHs32] at hGeHs; rw [hAddHsHc] at hLtEnd; omega
              have hCurLtH : cur.toNat < sh.hes.length := by omega
              apply wp_join_group (ts := []) (P := fun () mx =>
                m = mx ∧ (0 < k.toNat → cur.toNat ≠ (sh.loops[lI.toNat]'hLLt).heStart))
              · rintro _Jcy ⟨⟩ _ ⟨rfl, hNoEarly⟩
                rcases hHes cur.toNat hCurLtH with ⟨hE032, hS032, hLp032, _, hNx32, hPv32,
                  hSh032, lE0, lS0, lLp0, _, lNx, lPv, lSh0⟩
                rw [← vkab_bv64_mul_off hp cur 32] at lE0 lS0 lLp0 lNx lPv lSh0
                fsteps_straight; apply vkab_wp_load32 lNx; fsteps_straight; apply vkab_wp_load32 lPv
                fsteps_straight; fguard => hGe hNxLt
                · exact hFailK fun hs => by
                    have h1 := hs.2.2.2.1; rw [← hCurEq, vkab_getD_eq sh.hes hCurLtH] at h1
                    exact vkab_u32_bad_lt hNx32 hnh hGe h1
                fsteps_straight; fguard => hGe hPvLt
                · exact hFailK fun hs => by
                    have h1 := hs.2.2.2.2.1; rw [← hCurEq, vkab_getD_eq sh.hes hCurLtH] at h1
                    exact vkab_u32_bad_lt hPv32 hnh hGe h1
                have hNxN : (sh.hes[cur.toNat]'hCurLtH).next < sh.hes.length :=
                  hlh.symm ▸ vkab_u32_lt_nat hNx32 hnh hNxLt
                have hPvN : (sh.hes[cur.toNat]'hCurLtH).prev < sh.hes.length :=
                  hlh.symm ▸ vkab_u32_lt_nat hPv32 hnh hPvLt
                fsteps_straight; apply vkab_wp_load32 lLp0; fsteps_straight; fguard => hNe hLpEq
                · exact hFailK fun hs => by
                    have h1 := hs.2.2.2.2.2.1; rw [← hCurEq, vkab_getD_eq sh.hes hCurLtH] at h1
                    exact vkab_u32_ne_bv64 hLp032 hNe h1
                fsteps_straight; apply vkab_wp_load32 lSh0; fsteps_straight; fguard => hNe hShEq
                · exact hFailK fun hs => by
                    have h1 := hs.2.2.2.2.2.2.1
                    rw [← hCurEq, vkab_getD_eq sh.hes hCurLtH, vkab_getD_eq sh.faces hFidN] at h1
                    exact vkab_u32_ne_nat hSh032 hShExp64 hNe h1
                obtain ⟨hE132, hS132, hNxPv32, lE1, lS1, lNxPv⟩ := vkab_he_nx_ro (hHes _ hNxN)
                obtain ⟨hPvNx32, lPvNx⟩ := vkab_he_pv_ro (hHes _ hPvN)
                have hNxO := vkab_u32_mul_off hp (sh.hes[cur.toNat]'hCurLtH).next 32 hNx32
                rw [← hNxO] at lE1 lS1 lNxPv
                rw [← vkab_u32_mul_off hp (sh.hes[cur.toNat]'hCurLtH).prev 32 hPv32] at lPvNx
                fsteps_straight; apply vkab_wp_load32 lNxPv; fsteps_straight; fguard => hNe hNxPvEq
                · exact hFailK fun hs => by
                    have h1 := hs.2.2.2.2.2.2.2.1
                    rw [← hCurEq, vkab_getD_eq sh.hes hCurLtH, vkab_getD_eq sh.hes hNxN] at h1
                    exact vkab_u32_ne_bv64 hNxPv32 hNe h1
                fsteps_straight; apply vkab_wp_load32 lPvNx; fsteps_straight; fguard => hNe hPvNxEq
                · exact hFailK fun hs => by
                    have h1 := hs.2.2.2.2.2.2.2.2.1
                    rw [← hCurEq, vkab_getD_eq sh.hes hCurLtH, vkab_getD_eq sh.hes hPvN] at h1
                    exact vkab_u32_ne_bv64 hPvNx32 hNe h1
                fsteps_straight; apply vkab_wp_load32 lE0; fsteps_straight; apply vkab_wp_load32 lS0
                fsteps_straight; apply vkab_wp_load32 lE1; fsteps_straight; apply vkab_wp_load32 lS1
                fsteps_straight; fguard => hGe hE0Lt
                · exact hFailK fun hs => by
                    have h1 := hs.2.2.2.2.2.2.2.2.2.1
                    rw [← hCurEq, vkab_getD_eq sh.hes hCurLtH] at h1
                    exact vkab_u32_bad_lt hE032 hne hGe h1
                fsteps_straight; fguard => hGe hE1Lt
                · exact hFailK fun hs => by
                    have h1 := hs.2.2.2.2.2.2.2.2.2.2.1
                    rw [← hCurEq, vkab_getD_eq sh.hes hCurLtH, vkab_getD_eq sh.hes hNxN] at h1
                    exact vkab_u32_bad_lt hE132 hne hGe h1
                fsteps_straight; fguard => hGt hS0Le
                · exact hFailK fun hs => by
                    have h1 := hs.2.2.2.2.2.2.2.2.2.2.2.1
                    rw [← hCurEq, vkab_getD_eq sh.hes hCurLtH] at h1
                    exact vkab_u32_bad_le hS032 hGt h1
                fsteps_straight; fguard => hGt hS1Le
                · exact hFailK fun hs => by
                    have h1 := hs.2.2.2.2.2.2.2.2.2.2.2.2.1
                    rw [← hCurEq, vkab_getD_eq sh.hes hCurLtH, vkab_getD_eq sh.hes hNxN] at h1
                    exact vkab_u32_bad_le hS132 hGt h1
                have hE0N : (sh.hes[cur.toNat]'hCurLtH).geomEdgeId < sh.edges.length :=
                  hle.symm ▸ vkab_u32_lt_nat hE032 hne hE0Lt
                have hE1N :
                    (sh.hes[(sh.hes[cur.toNat]'hCurLtH).next]'hNxN).geomEdgeId < sh.edges.length :=
                  hle.symm ▸ vkab_u32_lt_nat hE132 hne hE1Lt
                have hS01 := vkab_u32_le_nat hS032 hS0Le; have hS11 := vkab_u32_le_nat hS132 hS1Le
                obtain ⟨hVs032, hVe032, lVs0, lVe0⟩ := vkab_edge_verts_ro (hEds _ hE0N)
                obtain ⟨hVs132, hVe132, lVs1, lVe1⟩ := vkab_edge_verts_ro (hEds _ hE1N)
                rw [← vkab_u32_mul_off ep _ 144 hE032] at lVs0 lVe0
                rw [← vkab_u32_mul_off ep _ 144 hE132] at lVs1 lVe1
                fsteps_straight; apply vkab_wp_load32 lVs0; fsteps_straight
                apply wp_join_group (ts := [i64]) (P := fun (end0, ()) mx =>
                  m = mx ∧ end0.toNat = vkabHeEndVert sh.edges (sh.hes[cur.toNat]'hCurLtH))
                · rintro _Je0 ⟨end0, ⟨⟩⟩ _ ⟨rfl, hEnd0Eq⟩
                  fsteps_straight; apply vkab_wp_load32 lVe1; fsteps_straight
                  apply wp_join_group (ts := [i64]) (P := fun (st1, ()) mx =>
                    m = mx ∧ st1.toNat =
                      vkabHeStartVert sh.edges (sh.hes[(sh.hes[cur.toNat]'hCurLtH).next]'hNxN))
                  · rintro _Js1 ⟨st1, ⟨⟩⟩ _ ⟨rfl, hSt1Eq⟩
                    fsteps_straight; fguard => hNeV hEqV
                    · exact hFailK fun hs => by
                        have := hs.2.2.2.2.2.2.2.2.2.2.2.2.2
                        rw [← hCurEq, vkab_getD_eq sh.hes hCurLtH, vkab_getD_eq sh.hes hNxN] at this
                        exact hNeV (BitVec.eq_of_toNat_eq (hEnd0Eq.trans (this.trans hSt1Eq.symm)))
                    fsteps_straight; fjump
                    · rw [show (k + 1).toNat = k.toNat + 1 from hkInc]; omega
                    · rw [show (k + 1).toNat = k.toNat + 1 from hkInc]
                      refine ⟨rfl, by omega, ?_, fun j hj => ?_⟩
                      · simp only [vkabWalkHeNext]; rw [← hCurEq, vkab_getD_eq sh.hes hCurLtH]
                        exact vkab_bv32_zext64_toNat _ hNx32
                      · by_cases hjk : j = k.toNat
                        · subst hjk
                          exact vkab_lp_step_build hCurEq hCurRange hCurLtH hNoEarly hNxN hPvN hlh
                            hFidN hLp032 hLpEq hSh032 hShExp64 hShEq hNxPv32 hNxPvEq hPvNx32
                            hPvNxEq (by omega) (by omega) hS01 hS11 hEnd0Eq hSt1Eq hEqV
                        · exact hKPrev j (by omega)
                  · intro _Js1 _hJs1; fsteps_straight; fguard => hS1Ne0 hS1Eq0
                    · fsteps_straight; apply vkab_wp_load32 lVs1; fsteps_straight; fjump
                      refine ⟨rfl, ?_⟩
                      rw [vkab_shell_he_start_nz sh.edges _ hE1N
                        (vkab_u32_ne_nat hS132 (by decide) hS1Ne0)]
                      exact vkab_bv32_zext64_toNat _ hVs132
                    · fsteps_straight; fjump; refine ⟨rfl, ?_⟩
                      rw [vkab_shell_he_start_z sh.edges _ hE1N
                        (vkab_u32_eq_nat hS132 (by decide) hS1Eq0)]
                      exact vkab_bv32_zext64_toNat _ hVe132
                · intro _Je0 _hJe0; fsteps_straight; fguard => hS0Ne0 hS0Eq0
                  · fsteps_straight; apply vkab_wp_load32 lVe0; fsteps_straight; fjump
                    refine ⟨rfl, ?_⟩
                    rw [vkab_shell_he_end_nz sh.edges _ hE0N
                      (vkab_u32_ne_nat hS032 (by decide) hS0Ne0)]
                    exact vkab_bv32_zext64_toNat _ hVe032
                  · fsteps_straight; fjump; refine ⟨rfl, ?_⟩
                    rw [vkab_shell_he_end_z sh.edges _ hE0N
                      (vkab_u32_eq_nat hS032 (by decide) hS0Eq0)]
                    exact vkab_bv32_zext64_toNat _ hVs032
              · intro _Jcy _hJcy; fsteps_straight; fguard => hkPos _
                · fsteps_straight; fguard => hEqHs hNeHs
                  · exact hFailK fun hs => by
                      have := hs.2.2.1 hkPos; have h1 := congrArg BitVec.toNat hEqHs
                      rw [vkab_bv32_zext64_toNat _ hHs32] at h1; omega
                  · fsteps_straight; fjump
                    exact ⟨rfl, fun _ hEq => hNeHs (BitVec.eq_of_toNat_eq
                      (by rw [vkab_bv32_zext64_toNat _ hHs32, hEq]))⟩
                · fsteps_straight; fjump; exact ⟨rfl, fun hPos => by omega⟩
            · rw [vkab_bv32_zext64_toNat _ hHc32] at hkDone
              have hkEnd : k.toNat = (sh.loops[lI.toNat]'hLLt).heCnt := by omega
              rw [hkEnd] at hCurEq; fsteps_straight; fguard => hNeC hEqC
              · exact hF6.val fun h => by
                  have := (h.2.2.2 lI.toNat hLLt).2.2.2.2.1
                  exact hNeC (BitVec.eq_of_toNat_eq
                    (by rw [vkab_bv32_zext64_toNat _ hHs32, hCurEq, this]))
              have hWalkClose :
                  vkabWalkHeNext sh.hes (sh.loops[lI.toNat]'hLLt).heStart
                    (sh.loops[lI.toNat]'hLLt).heCnt = (sh.loops[lI.toNat]'hLLt).heStart := by
                have := congrArg BitVec.toNat hEqC
                rw [vkab_bv32_zext64_toNat _ hHs32] at this; omega
              fsteps_straight; fjump
              · rw [show (lI + 1).toNat = lI.toNat + 1 from hL1]; omega
              · rw [show (lI + 1).toNat = lI.toNat + 1 from hL1,
                  vkab_u32_add_toNat hHc32 (by omega), vkab_foldl_take_step sh.loops (·.heCnt) hLLt,
                  ← hSumHEq]
                exact ⟨rfl, by omega, by omega, rfl, vkab_prefix_step hLLt hLPrev
                  ⟨vkab_u32_pos hHcPos, hHsN.trans hSumHEq, hHcBd, by omega, hWalkClose,
                    fun j hj => hKPrev j (by omega)⟩⟩
        · rw [vkab_bv64_ofNat_toNat hnl, ← hll] at hLDone
          have hLEnd : lI.toNat = sh.loops.length := by omega
          fsteps_straight; fguard => hNe hSumHEnd
          · exact hF6.val fun h => vkab_sum_ne_fail hnh hLEnd hSumHEq hNe h.2.1
          have hLAll := vkab_sum_eq_ok hnh hLEnd hSumHEq hSumHEnd
          have hLAllOk : ∀ (li : Nat) (hli : li < sh.loops.length),
              VkabLpEntryOk sh li (sh.loops[li]'hli) := fun li hli => hLPrev li (by omega)
          exact hHold.val 1#64 (Or.inl rfl)
            ⟨fun _ => ⟨hFAll, hLAll, hFAllOk, hLAllOk⟩, fun _ => rfl⟩

#assert_std3 vkab_check_shell_he_loops_wp

/-! ## 3. Function `21b`: `brep_vkab_check_shell_loops_wp` -/

/-- 21b. `brep_vkab_check_shell_loops_wp` (partition, `WR5` void & single-cycle validator). -/
public theorem vkab_check_shell_loops_wp (Γ : Env)
    (hHeLoops : Γ.Has "brep_vkab_check_shell_he_loops" vkabCheckShellHeLoopsSpec) :
    ∀ xs m Q X, vkabCheckShellLoopsSpec xs m Q X →
      Func.wp Γ brep_vkab_check_shell_loops.body xs m Q X := by
  dsimp [brep_vkab_check_shell_loops]
  rintro ⟨hdrPtr, bufsPtr, ⟨⟩⟩ m Q X hPre
  unfold Func.wp brep_vkab_check_shell_loops_body
  rcases hPre with ⟨hNull, hQ⟩ | ⟨hhNe, hbNe, sh, caps, hHdr, hBufs, hQ⟩
  · rcases hNull with rfl | rfl
    · fsteps_straight; fguard => _ _; exact hQ
    · fsteps_straight; fguard => _ _; · exact hQ
      · fsteps_straight; fguard => _ _; exact hQ
  have hHold : VkabHold (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ VkabShellLoopsOk sh ∧ VkabShellCapsFit sh.hdr caps) →
      (¬ VkabShellCapsFit sh.hdr caps → rc ≠ 1#64) → Q (rc, ()) m) := ⟨hQ⟩
  clear hQ
  have hF6 : VkabHold (¬ VkabShellLoopsOk sh → Q (6#64, ()) m) := ⟨fun hNot =>
    hHold.val 6#64 (Or.inr (Or.inr rfl))
      ⟨(fun h => nomatch h), (fun h => absurd h.1 hNot)⟩ (fun _ h => nomatch h)⟩
  have hF5 : VkabHold (¬ VkabShellCapsFit sh.hdr caps → Q (5#64, ()) m) := ⟨fun hNot =>
    hHold.val 5#64 (Or.inr (Or.inl rfl))
      ⟨(fun h => nomatch h), (fun h => absurd h.2 hNot)⟩ (fun _ h => nomatch h)⟩
  have hHdrR := hHdr; have hBufsR := hBufs
  rcases hHdr with ⟨hnv, hns, hnc, hnk, hnp2, hnpc, hne, hnh, hnl, hnf, hnsh, hnsol, hcs, _,
    lnv, lns, lnc, lnk, lnp2, lnpc, lne, lnh, lnl, lnf, lnsh, lnsol, lcs, _⟩
  rcases hBufs with ⟨vp, sp, cp, kp, p2p, pcp, ep, hp, lp, fp, shp, sop,
    hvpNe, hspNe, hepNe, hhpNe, hlpNe, hfpNe, hshpNe, hsopNe, _, _, _, _,
    hvc, hsc, hcc, hkc, hp2c, hpcc, hec, hhc, hlc, hfc, hshc, hsoc,
    lvp, lvc, lsp, lsc, _, lcc, _, lkc, _, lp2c, _, lpcc, lep, lec, lhp, lhc,
    llp, llc, lfp, lfc, lshp, lshc, lsop, lsoc, hLens, _, _, _, _, _, _, _, _, _, hFcs, hShs, hSols⟩
  fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lnv; fsteps_straight; apply vkab_wp_load64 lns
  fsteps_straight; apply vkab_wp_load64 lne; fsteps_straight; apply vkab_wp_load64 lnh
  fsteps_straight; apply vkab_wp_load64 lnl; fsteps_straight; apply vkab_wp_load64 lnf
  fsteps_straight; apply vkab_wp_load64 lnsh; fsteps_straight; apply vkab_wp_load64 lnsol
  fsteps_straight; fguard => h0 hNvP
  · exact hF6.val fun h => vkab_bad_pos hnv h0 (vkab_loopsOk_unpack h).1.nvPos
  fsteps_straight; fguard => h0 hNvM
  · exact hF6.val fun h => vkab_bad_max hnv h0 (vkab_loopsOk_unpack h).1.nvMax
  fsteps_straight; fguard => h0 hNsP
  · exact hF6.val fun h => vkab_bad_pos hns h0 (vkab_loopsOk_unpack h).1.nsPos
  fsteps_straight; fguard => h0 hNsM
  · exact hF6.val fun h => vkab_bad_max hns h0 (vkab_loopsOk_unpack h).1.nsMax
  fsteps_straight; apply vkab_wp_load64 lnc; fsteps_straight; fguard => h0 hNcM
  · exact hF6.val fun h => vkab_bad_max hnc h0 (vkab_loopsOk_unpack h).1.ncMax
  fsteps_straight; apply vkab_wp_load64 lnk; fsteps_straight; fguard => h0 hNkM
  · exact hF6.val fun h => vkab_bad_max hnk h0 (vkab_loopsOk_unpack h).1.nkMax
  fsteps_straight; apply vkab_wp_load64 lnp2; fsteps_straight; fguard => h0 hNp2M
  · exact hF6.val fun h => vkab_bad_max hnp2 h0 (vkab_loopsOk_unpack h).1.np2Max
  fsteps_straight; apply vkab_wp_load64 lnpc; fsteps_straight; fguard => h0 hNpcM
  · exact hF6.val fun h => vkab_bad_max hnpc h0 (vkab_loopsOk_unpack h).1.npcMax
  fsteps_straight; fguard => h0 hNeP
  · exact hF6.val fun h => vkab_bad_pos hne h0 (vkab_loopsOk_unpack h).1.nePos
  fsteps_straight; fguard => h0 hNeM
  · exact hF6.val fun h => vkab_bad_max hne h0 (vkab_loopsOk_unpack h).1.neMax
  have hNeBd : 0 < sh.hdr.nEdges ∧ sh.hdr.nEdges ≤ 16384 :=
    ⟨vkab_nat_pos_of_ne0 hNeP, vkab_nat_le_of_le hne hNeM⟩
  fsteps_straight; fguard => h0 hNhP
  · exact hF6.val fun h => vkab_bad_pos hnh h0 (vkab_loopsOk_unpack h).1.nhPos
  fsteps_straight; fguard => h0 hNhM
  · exact hF6.val fun h => vkab_bad_max hnh h0 (vkab_loopsOk_unpack h).1.nhMax
  fsteps_straight; fguard => h0 hNh2E
  · exact hF6.val fun h => h0 ((vkab_bv64_mul2_eq hnh hNeBd.2).mpr (vkab_loopsOk_unpack h).1.nh2e)
  fsteps_straight; fguard => h0 hNlP
  · exact hF6.val fun h => vkab_bad_pos hnl h0 (vkab_loopsOk_unpack h).1.nlPos
  fsteps_straight; fguard => h0 hNlM
  · exact hF6.val fun h => vkab_bad_max hnl h0 (vkab_loopsOk_unpack h).1.nlMax
  fsteps_straight; fguard => h0 hNfP
  · exact hF6.val fun h => vkab_bad_pos hnf h0 (vkab_loopsOk_unpack h).1.nfPos
  fsteps_straight; fguard => h0 hNfM
  · exact hF6.val fun h => vkab_bad_max hnf h0 (vkab_loopsOk_unpack h).1.nfMax
  fsteps_straight; fguard => h0 hNshP
  · exact hF6.val fun h => vkab_bad_pos hnsh h0 (vkab_loopsOk_unpack h).1.nshPos
  fsteps_straight; fguard => h0 hNshM
  · exact hF6.val fun h => vkab_bad_max hnsh h0 (vkab_loopsOk_unpack h).1.nshMax
  fsteps_straight; fguard => h0 hNsolP
  · exact hF6.val fun h => vkab_bad_pos hnsol h0 (vkab_loopsOk_unpack h).1.nsolPos
  fsteps_straight; fguard => h0 hNsolM
  · exact hF6.val fun h => vkab_bad_max hnsol h0 (vkab_loopsOk_unpack h).1.nsolMax
  fsteps_straight; apply vkab_wp_load64 lcs; fsteps_straight; fguard => h0 hCsP
  · exact hF6.val fun h => vkab_bad_pos hcs h0 (vkab_loopsOk_unpack h).1.csPos
  fsteps_straight; apply vkab_wp_load64 lcs; fsteps_straight; fguard => h0 hCsM
  · exact hF6.val fun h => vkab_bad_max hcs h0 (vkab_loopsOk_unpack h).1.csMax
  fsteps_straight; apply vkab_wp_load64 lvc; fsteps_straight; fguard => h0 hC1
  · exact hF5.val fun h => vkab_bad_cap hvc hnv h0 h.1
  fsteps_straight; apply vkab_wp_load64 lsc; fsteps_straight; fguard => h0 hC2
  · exact hF5.val fun h => vkab_bad_cap hsc hns h0 h.2.1
  fsteps_straight; apply vkab_wp_load64 lcc; fsteps_straight; apply vkab_wp_load64 lnc
  fsteps_straight; fguard => h0 hC3; · exact hF5.val fun h => vkab_bad_cap hcc hnc h0 h.2.2.1
  fsteps_straight; apply vkab_wp_load64 lkc; fsteps_straight; apply vkab_wp_load64 lnk
  fsteps_straight; fguard => h0 hC4; · exact hF5.val fun h => vkab_bad_cap hkc hnk h0 h.2.2.2.1
  fsteps_straight; apply vkab_wp_load64 lp2c; fsteps_straight; apply vkab_wp_load64 lnp2
  fsteps_straight; fguard => h0 hC5; · exact hF5.val fun h => vkab_bad_cap hp2c hnp2 h0 h.2.2.2.2.1
  fsteps_straight; apply vkab_wp_load64 lpcc; fsteps_straight; apply vkab_wp_load64 lnpc
  fsteps_straight; fguard => h0 hC6
  · exact hF5.val fun h => vkab_bad_cap hpcc hnpc h0 h.2.2.2.2.2.1
  fsteps_straight; apply vkab_wp_load64 lec; fsteps_straight; fguard => h0 hC7
  · exact hF5.val fun h => vkab_bad_cap hec hne h0 h.2.2.2.2.2.2.1
  fsteps_straight; apply vkab_wp_load64 lhc; fsteps_straight; fguard => h0 hC8
  · exact hF5.val fun h => vkab_bad_cap hhc hnh h0 h.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkab_wp_load64 llc; fsteps_straight; fguard => h0 hC9
  · exact hF5.val fun h => vkab_bad_cap hlc hnl h0 h.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkab_wp_load64 lfc; fsteps_straight; fguard => h0 hC10
  · exact hF5.val fun h => vkab_bad_cap hfc hnf h0 h.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkab_wp_load64 lshc; fsteps_straight; fguard => h0 hC11
  · exact hF5.val fun h => vkab_bad_cap hshc hnsh h0 h.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkab_wp_load64 lsoc; fsteps_straight; fguard => h0 hC12
  · exact hF5.val fun h => vkab_bad_cap hsoc hnsol h0 h.2.2.2.2.2.2.2.2.2.2.2
  have hFit : VkabShellCapsFit sh.hdr caps :=
    ⟨vkab_nat_le_of_bv_le hnv hvc hC1, vkab_nat_le_of_bv_le hns hsc hC2,
     vkab_nat_le_of_bv_le hnc hcc hC3, vkab_nat_le_of_bv_le hnk hkc hC4,
     vkab_nat_le_of_bv_le hnp2 hp2c hC5, vkab_nat_le_of_bv_le hnpc hpcc hC6,
     vkab_nat_le_of_bv_le hne hec hC7, vkab_nat_le_of_bv_le hnh hhc hC8,
     vkab_nat_le_of_bv_le hnl hlc hC9, vkab_nat_le_of_bv_le hnf hfc hC10,
     vkab_nat_le_of_bv_le hnsh hshc hC11, vkab_nat_le_of_bv_le hnsol hsoc hC12⟩
  obtain ⟨hlv, hls, hlcP, hlkP, hlp2P, hlpcP, hle, hlh, hll, hlf, hlsh, hlsol⟩ := hLens hFit
  have hHdrOk : VkabHdrProj sh :=
    ⟨vkab_nat_pos_of_ne0 hNvP, vkab_nat_le_of_le hnv hNvM, hlv, vkab_nat_pos_of_ne0 hNsP,
     vkab_nat_le_of_le hns hNsM, hls, vkab_nat_le_of_le hnc hNcM, hlcP,
     vkab_nat_le_of_le hnk hNkM, hlkP, vkab_nat_le_of_le hnp2 hNp2M, hlp2P,
     vkab_nat_le_of_le hnpc hNpcM, hlpcP, hNeBd.1, hNeBd.2, hle,
     vkab_nat_pos_of_ne0 hNhP, vkab_nat_le_of_le hnh hNhM, (vkab_bv64_mul2_eq hnh hNeBd.2).mp hNh2E,
     hlh, vkab_nat_pos_of_ne0 hNlP, vkab_nat_le_of_le hnl hNlM, hll,
     vkab_nat_pos_of_ne0 hNfP, vkab_nat_le_of_le hnf hNfM, hlf,
     vkab_nat_pos_of_ne0 hNshP, vkab_nat_le_of_le hnsh hNshM, hlsh,
     vkab_nat_pos_of_ne0 hNsolP, vkab_nat_le_of_le hnsol hNsolM, hlsol,
     vkab_nat_pos_of_ne0 hCsP, vkab_nat_le_of_le hcs hCsM⟩
  have hNsh16 : sh.hdr.nShells ≤ 16384 := hHdrOk.nshMax
  have hNf16 : sh.hdr.nFaces ≤ 16384 := hHdrOk.nfMax
  have hNsol16 : sh.hdr.nSolids ≤ 16384 := hHdrOk.nsolMax
  fsteps_straight; apply vkab_wp_load64 lvp; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lsp; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lep; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lhp; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 llp; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lfp; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lshp; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lsop; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lsop; fsteps_straight; apply vkab_wp_load64 lshp
  fsteps_straight; apply vkab_wp_load64 lfp; fsteps_straight
  floop_inv
    (inv := fun (sumSh, sol, ()) ml =>
      m = ml ∧ ∃ (hSolLe : sol.toNat ≤ sh.solids.length), sumSh.toNat ≤ sh.hdr.nShells ∧
        sumSh.toNat = (sh.solids.take sol.toNat).foldl (fun a x => a + x.shellCnt) 0 ∧
        ∀ (si : Nat) (hsi : si < sol.toNat),
          VkabSolEntryOk sh si (sh.solids[si]'(Nat.lt_of_lt_of_le hsi hSolLe)))
    (μ := fun (_, sol, ()) => sh.solids.length - sol.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, rfl, fun _ h => by simp at h⟩
  · rename_i ihSol hSolLe hSumShLe hSumShEq hSolPrev
    fsteps_straight; fguard => hSolLt hSolDone
    · rw [vkab_bv64_ofNat_toNat hnsol, ← hlsol] at hSolLt
      have hSol1 := vkab_bv64_add1_toNat (x := sol) (by omega)
      rcases hSols sol.toNat hSolLt with ⟨hSid32, hSs32, hSc32, lSid, lSs, lSc⟩
      rw [← vkab_bv64_mul_off sop sol 16] at lSid lSs lSc
      fsteps_straight; apply vkab_wp_load32 lSs; fsteps_straight; apply vkab_wp_load32 lSc
      fsteps_straight; apply vkab_wp_load32 lSid; fsteps_straight; fguard => hNe hIdEq
      · exact hF6.val fun h =>
          vkab_u32_ne_bv64 hSid32 hNe ((vkab_loopsOk_unpack h).2.2.2.1 sol.toNat hSolLt).1
      fsteps_straight; fguard => hEq0 hScPos
      · exact hF6.val fun h => vkab_u32_bad_pos hSc32 hEq0
          ((vkab_loopsOk_unpack h).2.2.2.1 sol.toNat hSolLt).2.1
      fsteps_straight; fguard => hNe hSsEq
      · exact hF6.val fun h => vkab_u32_ne_bv64 hSs32 hNe
          (((vkab_loopsOk_unpack h).2.2.2.1 sol.toNat hSolLt).2.2.1.trans hSumShEq.symm)
      have hSsN := vkab_u32_eq_bv64 hSs32 hSsEq
      have hSsLeNsh : (sh.solids[sol.toNat]'hSolLt).shellStart ≤ sh.hdr.nShells :=
        hSsN.symm ▸ hSumShLe
      fsteps_straight; fguard => hGt hScFit
      · exact hF6.val fun h => vkab_u32_bad_sub hSs32 hSc32 hnsh hSsLeNsh hGt
          ((vkab_loopsOk_unpack h).2.2.2.1 sol.toNat hSolLt).2.2.2.1
      have hScBd : (sh.solids[sol.toNat]'hSolLt).shellStart +
          (sh.solids[sol.toNat]'hSolLt).shellCnt ≤ sh.hdr.nShells :=
        (vkab_u32_sub_fit hSs32 hSc32 hnsh hSsLeNsh).mp hScFit
      have hScP := vkab_u32_pos hScPos
      have hSsLtSh : (sh.solids[sol.toNat]'hSolLt).shellStart < sh.shells.length := by omega
      rcases hShs (sh.solids[sol.toNat]'hSolLt).shellStart hSsLtSh with
        ⟨_, hShSol32, hShV32, _, _, _, lShSol, lShV, _, _⟩
      rw [← vkab_u32_mul_off shp (sh.solids[sol.toNat]'hSolLt).shellStart 32 hSs32] at lShSol lShV
      fsteps_straight; apply vkab_wp_load32 lShSol; fsteps_straight; fguard => hNe hShSolEq
      · exact hF6.val fun h => by
          have := ((vkab_loopsOk_unpack h).2.2.2.1 sol.toNat hSolLt).2.2.2.2.1
          rw [vkab_getD_eq sh.shells hSsLtSh] at this; exact vkab_u32_ne_bv64 hShSol32 hNe this
      fsteps_straight; apply vkab_wp_load32 lShV; fsteps_straight; fguard => hNe hShVEq
      · exact hF6.val fun h => by
          have := ((vkab_loopsOk_unpack h).2.2.2.1 sol.toNat hSolLt).2.2.2.2.2.1
          rw [vkab_getD_eq sh.shells hSsLtSh] at this
          exact vkab_u32_ne_nat hShV32 (by decide) hNe this
      fsteps_straight
      floop_inv
        (inv := fun (k, ()) ml2 =>
          m = ml2 ∧ 1 ≤ k.toNat ∧ k.toNat ≤ (sh.solids[sol.toNat]'hSolLt).shellCnt ∧
          ∀ j, 1 ≤ j → j < k.toNat →
            (sh.shells.getD ((sh.solids[sol.toNat]'hSolLt).shellStart + j) default).solidId =
              sol.toNat ∧
            (sh.shells.getD ((sh.solids[sol.toNat]'hSolLt).shellStart + j) default).isVoid = 1)
        (μ := fun (k, ()) => (sh.solids[sol.toNat]'hSolLt).shellCnt - k.toNat)
      · fjump; exact ⟨rfl, by decide, hScP,
          fun _ h1 h2 => by rw [show (1 : BitVec 64).toNat = 1 from rfl] at h2; omega⟩
      · rename_i ihK hk1 hkLe hKPrev
        fsteps_straight; fguard => hkLt hkDone
        · rw [vkab_bv32_zext64_toNat _ hSc32] at hkLt
          have hkInc := vkab_bv64_add1_toNat (x := k) (by omega)
          have hIdxLt : (sh.solids[sol.toNat]'hSolLt).shellStart + k.toNat < sh.shells.length := by
            omega
          rcases hShs _ hIdxLt with ⟨_, hKSol32, hKV32, _, _, _, lKSol, lKV, _, _⟩
          rw [← vkab_u32_idx_off shp k 32 hSs32 (by omega)] at lKSol lKV
          fsteps_straight; apply vkab_wp_load32 lKSol; fsteps_straight; fguard => hNe hKSolEq
          · exact hF6.val fun h => by
              have := (((vkab_loopsOk_unpack h).2.2.2.1 sol.toNat hSolLt).2.2.2.2.2.2
                k.toNat hk1 hkLt).1
              rw [vkab_getD_eq sh.shells hIdxLt] at this; exact vkab_u32_ne_bv64 hKSol32 hNe this
          fsteps_straight; apply vkab_wp_load32 lKV; fsteps_straight; fguard => hNe hKVEq
          · exact hF6.val fun h => by
              have := (((vkab_loopsOk_unpack h).2.2.2.1 sol.toNat hSolLt).2.2.2.2.2.2
                k.toNat hk1 hkLt).2
              rw [vkab_getD_eq sh.shells hIdxLt] at this
              exact vkab_u32_ne_nat hKV32 (by decide) hNe this
          fsteps_straight; fjump
          · rw [show (k + 1).toNat = k.toNat + 1 from hkInc]; omega
          · rw [show (k + 1).toNat = k.toNat + 1 from hkInc]
            refine ⟨rfl, by omega, by omega, fun j hj1 hj2 => ?_⟩
            by_cases hjk : j = k.toNat
            · subst hjk; rw [vkab_getD_eq sh.shells hIdxLt]
              exact ⟨vkab_u32_eq_bv64 hKSol32 hKSolEq, vkab_u32_eq_nat hKV32 (by decide) hKVEq⟩
            · exact hKPrev j hj1 (by omega)
        · rw [vkab_bv32_zext64_toNat _ hSc32] at hkDone; fsteps_straight; fjump
          · rw [show (sol + 1).toNat = sol.toNat + 1 from hSol1]; omega
          · rw [show (sol + 1).toNat = sol.toNat + 1 from hSol1,
              vkab_u32_add_toNat hSc32 (by omega), vkab_foldl_take_step sh.solids (·.shellCnt)
                hSolLt, ← hSumShEq]
            refine ⟨rfl, by omega, by omega, rfl, vkab_prefix_step hSolLt hSolPrev
              ⟨vkab_u32_eq_bv64 hSid32 hIdEq, hScP, hSsN.trans hSumShEq, hScBd, ?_, ?_,
                fun j hj1 hj2 => hKPrev j hj1 (by omega)⟩⟩
            · rw [vkab_getD_eq sh.shells hSsLtSh]; exact vkab_u32_eq_bv64 hShSol32 hShSolEq
            · rw [vkab_getD_eq sh.shells hSsLtSh]; exact vkab_u32_eq_nat hShV32 (by decide) hShVEq
    · rw [vkab_bv64_ofNat_toNat hnsol, ← hlsol] at hSolDone
      have hSolEnd : sol.toNat = sh.solids.length := by omega
      fsteps_straight; fguard => hNe hSumShEnd
      · exact hF6.val fun h =>
          vkab_sum_ne_fail hnsh hSolEnd hSumShEq hNe (vkab_loopsOk_unpack h).2.1
      have hSolAll := vkab_sum_eq_ok hnsh hSolEnd hSumShEq hSumShEnd
      have hSolAllOk : ∀ (si : Nat) (hsi : si < sh.solids.length),
          VkabSolEntryOk sh si (sh.solids[si]'hsi) := fun si hsi => hSolPrev si (by omega)
      fsteps_straight
      floop_inv
        (inv := fun (sumF, shI, ()) ml =>
          m = ml ∧ ∃ (hShLe : shI.toNat ≤ sh.shells.length), sumF.toNat ≤ sh.hdr.nFaces ∧
            sumF.toNat = (sh.shells.take shI.toNat).foldl (fun a x => a + x.faceCnt) 0 ∧
            ∀ (si : Nat) (hsi : si < shI.toNat),
              VkabShEntryOk sh si (sh.shells[si]'(Nat.lt_of_lt_of_le hsi hShLe)))
        (μ := fun (_, shI, ()) => sh.shells.length - shI.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, rfl, fun _ h => by simp at h⟩
      · rename_i ihSh hShLe hSumFLe hSumFEq hShPrev
        fsteps_straight; fguard => hShLt hShDone
        · rw [vkab_bv64_ofNat_toNat hnsh, ← hlsh] at hShLt
          have hSh1 := vkab_bv64_add1_toNat (x := shI) (by omega)
          rcases hShs shI.toNat hShLt with ⟨hShId32, _, _, hFs32, hFc32, lShId, _, _, lFs, lFc⟩
          rw [← vkab_bv64_mul_off shp shI 32] at lShId lFs lFc
          fsteps_straight; apply vkab_wp_load32 lFs; fsteps_straight; apply vkab_wp_load32 lFc
          fsteps_straight; apply vkab_wp_load32 lShId; fsteps_straight; fguard => hNe hIdEq
          · exact hF6.val fun h =>
              vkab_u32_ne_bv64 hShId32 hNe ((vkab_loopsOk_unpack h).2.2.2.2.1 shI.toNat hShLt).1
          fsteps_straight; fguard => hEq0 hFcPos
          · exact hF6.val fun h => vkab_u32_bad_pos hFc32 hEq0
              ((vkab_loopsOk_unpack h).2.2.2.2.1 shI.toNat hShLt).2.1
          fsteps_straight; fguard => hNe hFsEq
          · exact hF6.val fun h => vkab_u32_ne_bv64 hFs32 hNe
              (((vkab_loopsOk_unpack h).2.2.2.2.1 shI.toNat hShLt).2.2.1.trans hSumFEq.symm)
          have hFsN := vkab_u32_eq_bv64 hFs32 hFsEq
          have hFsLeNf : (sh.shells[shI.toNat]'hShLt).faceStart ≤ sh.hdr.nFaces :=
            hFsN.symm ▸ hSumFLe
          fsteps_straight; fguard => hGt hFcFit
          · exact hF6.val fun h => vkab_u32_bad_sub hFs32 hFc32 hnf hFsLeNf hGt
              ((vkab_loopsOk_unpack h).2.2.2.2.1 shI.toNat hShLt).2.2.2.1
          have hFcBd : (sh.shells[shI.toNat]'hShLt).faceStart +
              (sh.shells[shI.toNat]'hShLt).faceCnt ≤ sh.hdr.nFaces :=
            (vkab_u32_sub_fit hFs32 hFc32 hnf hFsLeNf).mp hFcFit
          fsteps_straight
          floop_inv
            (inv := fun (k, ()) ml2 =>
              m = ml2 ∧ k.toNat ≤ (sh.shells[shI.toNat]'hShLt).faceCnt ∧
              ∀ j, j < k.toNat →
                (sh.faces.getD ((sh.shells[shI.toNat]'hShLt).faceStart + j) default).shellId =
                  shI.toNat)
            (μ := fun (k, ()) => (sh.shells[shI.toNat]'hShLt).faceCnt - k.toNat)
          · fjump; exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩
          · rename_i ihK hkLe hKPrev
            fsteps_straight; fguard => hkLt hkDone
            · rw [vkab_bv32_zext64_toNat _ hFc32] at hkLt
              have hkInc := vkab_bv64_add1_toNat (x := k) (by omega)
              have hIdxLt :
                  (sh.shells[shI.toNat]'hShLt).faceStart + k.toNat < sh.faces.length := by omega
              rcases hFcs _ hIdxLt with ⟨_, hFSh64, _, _, _, _, _, _, _, lFSh, _, _, _, _, _, _⟩
              rw [← vkab_u32_idx_off fp k 64 hFs32 (by omega)] at lFSh
              fsteps_straight; apply vkab_wp_load64 lFSh; fsteps_straight; fguard => hNe hFShEq
              · exact hF6.val fun h => by
                  have := ((vkab_loopsOk_unpack h).2.2.2.2.1 shI.toNat hShLt).2.2.2.2 k.toNat hkLt
                  rw [vkab_getD_eq sh.faces hIdxLt] at this
                  exact hNe (BitVec.eq_of_toNat_eq (by rw [vkab_bv64_ofNat_toNat hFSh64, this]))
              fsteps_straight; fjump
              · rw [show (k + 1).toNat = k.toNat + 1 from hkInc]; omega
              · rw [show (k + 1).toNat = k.toNat + 1 from hkInc]
                refine ⟨rfl, by omega, fun j hj => ?_⟩
                by_cases hjk : j = k.toNat
                · subst hjk; rw [vkab_getD_eq sh.faces hIdxLt]
                  have := congrArg BitVec.toNat hFShEq; rwa [vkab_bv64_ofNat_toNat hFSh64] at this
                · exact hKPrev j (by omega)
            · rw [vkab_bv32_zext64_toNat _ hFc32] at hkDone; fsteps_straight; fjump
              · rw [show (shI + 1).toNat = shI.toNat + 1 from hSh1]; omega
              · rw [show (shI + 1).toNat = shI.toNat + 1 from hSh1,
                  vkab_u32_add_toNat hFc32 (by omega), vkab_foldl_take_step sh.shells (·.faceCnt)
                    hShLt, ← hSumFEq]
                exact ⟨rfl, by omega, by omega, rfl, vkab_prefix_step hShLt hShPrev
                  ⟨vkab_u32_eq_bv64 hShId32 hIdEq, vkab_u32_pos hFcPos, hFsN.trans hSumFEq, hFcBd,
                    fun j hj => hKPrev j (by omega)⟩⟩
        · rw [vkab_bv64_ofNat_toNat hnsh, ← hlsh] at hShDone
          have hShEnd : shI.toNat = sh.shells.length := by omega
          fsteps_straight; fguard => hNe hSumFEnd
          · exact hF6.val fun h =>
              vkab_sum_ne_fail hnf hShEnd hSumFEq hNe (vkab_loopsOk_unpack h).2.2.1
          have hShAll := vkab_sum_eq_ok hnf hShEnd hSumFEq hSumFEnd
          have hShAllOk : ∀ (si : Nat) (hsi : si < sh.shells.length),
              VkabShEntryOk sh si (sh.shells[si]'hsi) := fun si hsi => hShPrev si (by omega)
          fsteps_straight; apply wp_call_of_spec; apply hHeLoops
          dsimp only [vals, Arg.val, vkabCheckShellHeLoopsSpec]
          refine ⟨sh, caps, hHdrR, hBufsR, hFit, hHdrOk.nsPos, hHdrOk.nsMax, hNeBd.1, hNeBd.2,
            hHdrOk.nhPos, hHdrOk.nhMax, hHdrOk.nlPos, hHdrOk.nlMax, hHdrOk.nfPos, hHdrOk.nfMax,
            fun rc hDisj hIff => ?_⟩
          fsteps_straight
          rcases hDisj with rfl | rfl
          · have hOk := vkab_loopsOk_pack hHdrOk hSolAll hShAll hSolAllOk hShAllOk (hIff.mp rfl)
            exact hHold.val 1#64 (Or.inl rfl) ⟨fun _ => ⟨hOk, hFit⟩, fun _ => rfl⟩
              (fun hNot => absurd hFit hNot)
          · exact hF6.val fun h =>
              (mt hIff.mpr (by decide)) (vkab_loopsOk_unpack h).2.2.2.2.2

#assert_std3 vkab_check_shell_loops_wp

/-! ## 4. Function `22`: `brep_vkab_check_shell_watertight_wp` -/

/-- 22. `brep_vkab_check_shell_watertight_wp` (full watertight & twin-involution validator). -/
public theorem vkab_check_shell_watertight_wp (Γ : Env)
    (hLoops : Γ.Has "brep_vkab_check_shell_loops" vkabCheckShellLoopsSpec)
    (hSurf : Γ.Has "brep_vkab_check_surf" vkabCheckSurfSpec) :
    ∀ xs m Q X, vkabCheckShellWatertightSpec xs m Q X →
      Func.wp Γ brep_vkab_check_shell_watertight.body xs m Q X := by
  dsimp [brep_vkab_check_shell_watertight]
  rintro ⟨hdrPtr, bufsPtr, ⟨⟩⟩ m Q X hPre
  unfold Func.wp brep_vkab_check_shell_watertight_body
  rcases hPre with ⟨hNull, hQ⟩ | ⟨hhNe, hbNe, sh, caps, hHdr, hBufs, hQ⟩
  · apply wp_call_of_spec; apply hLoops; dsimp only [vals, Arg.val, vkabCheckShellLoopsSpec]
    left; refine ⟨hNull, ?_⟩; fsteps_straight; fguard => _ _; exact hQ
  have hHold : VkabHold (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ VkabShellWatertight sh ∧ VkabShellCapsFit sh.hdr caps) →
      (¬ VkabShellCapsFit sh.hdr caps → rc ≠ 1#64) → Q (rc, ()) m) := ⟨hQ⟩
  clear hQ
  apply wp_call_of_spec; apply hLoops; dsimp only [vals, Arg.val, vkabCheckShellLoopsSpec]
  right; refine ⟨hhNe, hbNe, sh, caps, hHdr, hBufs, fun rc hDisj hIff hNoFit => ?_⟩
  fsteps_straight; fguard => hNe1 hEq1
  · exact hHold.val rc hDisj
      ⟨(fun h1 => absurd h1 hNe1), (fun h => absurd ⟨h.1.1, h.2⟩ (mt hIff.mpr hNe1))⟩ hNoFit
  obtain ⟨hLoopsOk, hFit⟩ := hIff.mp hEq1
  have hF6 : VkabHold (¬ VkabShellWatertight sh → Q (6#64, ()) m) := ⟨fun hNot =>
    hHold.val 6#64 (Or.inr (Or.inr rfl))
      ⟨(fun h => nomatch h), (fun h => absurd h.1 hNot)⟩ (fun _ h => nomatch h)⟩
  rcases hHdr with ⟨hnv, hns, _, _, _, _, hne, hnh, _, _, _, _, _, _,
    lnv, lns, _, _, _, _, lne, lnh, _, _, _, _, _, _⟩
  rcases hBufs with ⟨_, sp, _, _, _, _, ep, hp, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, lsp, _, _, _, _, _, _, _, _, _, lep, _, lhp, _, _, _, _, _, _, _, _, _,
    hLens, _, ⟨_, hSurfs⟩, _, _, _, _, hEds, hHes, _, _, _, _⟩
  obtain ⟨_, hls, _, _, _, _, hle, hlh, _, _, _, _⟩ := hLens hFit
  fsteps_straight; apply vkab_wp_load64 lnv; fsteps_straight; apply vkab_wp_load64 lns
  fsteps_straight; apply vkab_wp_load64 lne; fsteps_straight; apply vkab_wp_load64 lnh
  fsteps_straight; apply vkab_wp_load64 lsp; fsteps_straight
  floop_inv
    (inv := fun (s, ()) ml =>
      m = ml ∧ ∃ (hsLe : s.toNat ≤ sh.surfs.length),
        ∀ (i : Nat) (hi : i < s.toNat), VkabSurfValid (sh.surfs[i]'(Nat.lt_of_lt_of_le hi hsLe)))
    (μ := fun (s, ()) => sh.surfs.length - s.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩
  · rename_i ihS hsLe hSPrev
    fsteps_straight; fguard => hsLt hsDone
    · rw [vkab_bv64_ofNat_toNat hns, ← hls] at hsLt
      have hs1 := vkab_bv64_add1_toNat (x := s) (by omega)
      obtain ⟨hSpNe, hSpRo⟩ := hSurfs s.toNat hsLt
      rw [← vkab_bv64_mul_off sp s 128] at hSpNe hSpRo
      fsteps_straight; apply wp_call_of_spec; apply hSurf
      dsimp only [vals, Arg.val, vkabCheckSurfSpec]
      right; refine ⟨hSpNe, sh.surfs[s.toNat]'hsLt, hSpRo, fun rcS _ hIffS => ?_⟩
      fsteps_straight; fguard => hNeS hEqS
      · exact hF6.val fun h =>
          (mt hIffS.mpr hNeS) (h.2.1 (sh.surfs[s.toNat]'hsLt) (List.getElem_mem hsLt))
      have hValidS := hIffS.mp hEqS
      fsteps_straight; fjump
      · rw [show (s + 1).toNat = s.toNat + 1 from hs1]; omega
      · rw [show (s + 1).toNat = s.toNat + 1 from hs1]
        exact ⟨rfl, by omega, vkab_prefix_step hsLt hSPrev hValidS⟩
    · rw [vkab_bv64_ofNat_toNat hns, ← hls] at hsDone
      have hsEnd : s.toNat = sh.surfs.length := by omega
      have hSurfsOk : ∀ su ∈ sh.surfs, VkabSurfValid su := fun su hmem => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem; exact hSPrev i (by omega)
      fsteps_straight; apply vkab_wp_load64 lep; fsteps_straight; apply vkab_wp_load64 lhp
      fsteps_straight
      floop_inv
        (inv := fun (e, ()) ml =>
          m = ml ∧ ∃ (heLe : e.toNat ≤ sh.edges.length),
            ∀ (ei : Nat) (hei : ei < e.toNat),
              let ed := sh.edges[ei]'(Nat.lt_of_lt_of_le hei heLe)
              ed.geomEdgeId = ei ∧ ed.vStart < sh.hdr.nVerts ∧ ed.vEnd < sh.hdr.nVerts ∧
              ed.hePos < sh.hdr.nHes ∧ ed.heNeg < sh.hdr.nHes ∧ ed.hePos ≠ ed.heNeg ∧
              vkabCurveLine ≤ ed.curveKind ∧ ed.curveKind ≤ vkabCurveRatBspline ∧
              (ed.curveKind = vkabCurveLine → ed.vStart ≠ ed.vEnd) ∧
              (sh.hes.getD ed.hePos default).geomEdgeId = ei ∧
              (sh.hes.getD ed.hePos default).sense = 1 ∧
              (sh.hes.getD ed.hePos default).twin = ed.heNeg ∧
              (sh.hes.getD ed.heNeg default).geomEdgeId = ei ∧
              (sh.hes.getD ed.heNeg default).sense = 0 ∧
              (sh.hes.getD ed.heNeg default).twin = ed.hePos ∧
              (sh.hes.getD ed.hePos default).shellId = (sh.hes.getD ed.heNeg default).shellId)
        (μ := fun (e, ()) => sh.edges.length - e.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩
      · rename_i ihE heLe hEPrev
        fsteps_straight; fguard => heLt heDone
        · rw [vkab_bv64_ofNat_toNat hne, ← hle] at heLt
          have he1 := vkab_bv64_add1_toNat (x := e) (by omega)
          let ed := sh.edges[e.toNat]'heLt
          rcases hEds e.toNat heLt with ⟨hEid32, hCk32, hVs32, hVe32, hHp32, hHn32,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            lEid, lCk, lVs, lVe, lHp, lHn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
          rw [← vkab_bv64_mul_off ep e 144] at lEid lCk lVs lVe lHp lHn
          fsteps_straight; apply vkab_wp_load32 lVs; fsteps_straight; apply vkab_wp_load32 lVe
          fsteps_straight; apply vkab_wp_load32 lHp; fsteps_straight; apply vkab_wp_load32 lHn
          fsteps_straight; apply vkab_wp_load32 lCk; fsteps_straight; apply vkab_wp_load32 lEid
          fsteps_straight; fguard => hNe hEidEq
          · exact hF6.val fun h => vkab_u32_ne_bv64 hEid32 hNe (h.2.2.1 e.toNat heLt).1
          fsteps_straight; fguard => hGe hVsLt
          · exact hF6.val fun h => by
              have := (h.2.2.1 e.toNat heLt).2.1
              rw [vkab_bv32_zext64_toNat _ hVs32, vkab_bv64_ofNat_toNat hnv] at hGe; omega
          fsteps_straight; fguard => hGe hVeLt
          · exact hF6.val fun h => by
              have := (h.2.2.1 e.toNat heLt).2.2.1
              rw [vkab_bv32_zext64_toNat _ hVe32, vkab_bv64_ofNat_toNat hnv] at hGe; omega
          fsteps_straight; fguard => hGe hHpLt
          · exact hF6.val fun h => by
              have := (h.2.2.1 e.toNat heLt).2.2.2.1
              rw [vkab_bv32_zext64_toNat _ hHp32, vkab_bv64_ofNat_toNat hnh] at hGe; omega
          fsteps_straight; fguard => hGe hHnLt
          · exact hF6.val fun h => by
              have := (h.2.2.1 e.toNat heLt).2.2.2.2.1
              rw [vkab_bv32_zext64_toNat _ hHn32, vkab_bv64_ofNat_toNat hnh] at hGe; omega
          fsteps_straight; fguard => hEq hHpNeHn
          · exact hF6.val fun h =>
              (h.2.2.1 e.toNat heLt).2.2.2.2.2.1 (vkab_u32_eq_u32 hHp32 hHn32 hEq)
          fsteps_straight; fguard => hLt1 hCkGe1
          · exact hF6.val fun h => by
              have := (h.2.2.1 e.toNat heLt).2.2.2.2.2.2.1
              rw [vkab_bv32_zext64_toNat _ hCk32] at hLt1; unfold vkabCurveLine at this; omega
          fsteps_straight; fguard => hGt5 hCkLe5
          · exact hF6.val fun h => by
              have := (h.2.2.1 e.toNat heLt).2.2.2.2.2.2.2.1
              rw [vkab_bv32_zext64_toNat _ hCk32] at hGt5
              unfold vkabCurveRatBspline at this; omega
          have hHpN : ed.hePos < sh.hes.length := hlh.symm ▸ vkab_u32_lt_nat hHp32 hnh hHpLt
          have hHnN : ed.heNeg < sh.hes.length := hlh.symm ▸ vkab_u32_lt_nat hHn32 hnh hHnLt
          apply wp_join_group (ts := []) (P := fun () mx =>
            m = mx ∧ (ed.curveKind = vkabCurveLine → ed.vStart ≠ ed.vEnd))
          · rintro _Jln ⟨⟩ _ ⟨rfl, hLineNe⟩
            rcases hHes ed.hePos hHpN with
              ⟨hPE32, hPS32, _, hPT32, _, _, hPSh32, lPE, lPS, _, lPT, _, _, lPSh⟩
            rcases hHes ed.heNeg hHnN with
              ⟨hNE32, hNS32, _, hNT32, _, _, hNSh32, lNE, lNS, _, lNT, _, _, lNSh⟩
            rw [← vkab_u32_mul_off hp ed.hePos 32 hHp32] at lPE lPS lPT lPSh
            rw [← vkab_u32_mul_off hp ed.heNeg 32 hHn32] at lNE lNS lNT lNSh
            fsteps_straight; apply vkab_wp_load32 lPE; fsteps_straight; fguard => hNe hPEEq
            · exact hF6.val fun h => by
                have := (h.2.2.1 e.toNat heLt).2.2.2.2.2.2.2.2.2.1
                rw [vkab_getD_eq sh.hes hHpN] at this; exact vkab_u32_ne_bv64 hPE32 hNe this
            fsteps_straight; apply vkab_wp_load32 lPS; fsteps_straight; fguard => hNe hPSEq
            · exact hF6.val fun h => by
                have := (h.2.2.1 e.toNat heLt).2.2.2.2.2.2.2.2.2.2.1
                rw [vkab_getD_eq sh.hes hHpN] at this
                exact vkab_u32_ne_nat hPS32 (by decide) hNe this
            fsteps_straight; apply vkab_wp_load32 lPT; fsteps_straight; fguard => hNe hPTEq
            · exact hF6.val fun h => by
                have := (h.2.2.1 e.toNat heLt).2.2.2.2.2.2.2.2.2.2.2.1
                rw [vkab_getD_eq sh.hes hHpN] at this; exact vkab_u32_ne_u32 hNe this
            fsteps_straight; apply vkab_wp_load32 lNE; fsteps_straight; fguard => hNe hNEEq
            · exact hF6.val fun h => by
                have := (h.2.2.1 e.toNat heLt).2.2.2.2.2.2.2.2.2.2.2.2.1
                rw [vkab_getD_eq sh.hes hHnN] at this; exact vkab_u32_ne_bv64 hNE32 hNe this
            fsteps_straight; apply vkab_wp_load32 lNS; fsteps_straight; fguard => hNe hNSEq
            · exact hF6.val fun h => by
                have := (h.2.2.1 e.toNat heLt).2.2.2.2.2.2.2.2.2.2.2.2.2.1
                rw [vkab_getD_eq sh.hes hHnN] at this
                exact vkab_u32_ne_nat hNS32 (by decide) hNe this
            fsteps_straight; apply vkab_wp_load32 lNT; fsteps_straight; fguard => hNe hNTEq
            · exact hF6.val fun h => by
                have := (h.2.2.1 e.toNat heLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                rw [vkab_getD_eq sh.hes hHnN] at this; exact vkab_u32_ne_u32 hNe this
            fsteps_straight; apply vkab_wp_load32 lPSh; fsteps_straight; apply vkab_wp_load32 lNSh
            fsteps_straight; fguard => hNe hShEq
            · exact hF6.val fun h => by
                have := (h.2.2.1 e.toNat heLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                rw [vkab_getD_eq sh.hes hHpN, vkab_getD_eq sh.hes hHnN] at this
                exact vkab_u32_ne_u32 hNe this
            fsteps_straight; fjump
            · rw [show (e + 1).toNat = e.toNat + 1 from he1]; omega
            · rw [show (e + 1).toNat = e.toNat + 1 from he1]
              refine ⟨rfl, by omega, fun ei hei => ?_⟩
              by_cases heiEq : ei = e.toNat
              · subst heiEq
                rw [vkab_getD_eq sh.hes hHpN, vkab_getD_eq sh.hes hHnN]
                exact ⟨vkab_u32_eq_bv64 hEid32 hEidEq,
                  vkab_u32_lt_nat hVs32 hnv hVsLt, vkab_u32_lt_nat hVe32 hnv hVeLt,
                  vkab_u32_lt_nat hHp32 hnh hHpLt, vkab_u32_lt_nat hHn32 hnh hHnLt,
                  vkab_u32_ne_u32 hHpNeHn,
                  by rw [vkab_bv32_zext64_toNat _ hCk32] at hCkGe1; unfold vkabCurveLine; omega,
                  by rw [vkab_bv32_zext64_toNat _ hCk32] at hCkLe5
                     unfold vkabCurveRatBspline; omega,
                  hLineNe, vkab_u32_eq_bv64 hPE32 hPEEq, vkab_u32_eq_nat hPS32 (by decide) hPSEq,
                  vkab_u32_eq_u32 hPT32 hHn32 hPTEq, vkab_u32_eq_bv64 hNE32 hNEEq,
                  vkab_u32_eq_nat hNS32 (by decide) hNSEq, vkab_u32_eq_u32 hNT32 hHp32 hNTEq,
                  vkab_u32_eq_u32 hPSh32 hNSh32 hShEq⟩
              · exact hEPrev ei (by omega)
          · intro _Jln _hJln; fsteps_straight; fguard => hCk1 hCkNe1
            · fsteps_straight; fguard => hVsEqVe hVsNeVe
              · exact hF6.val fun h =>
                  (h.2.2.1 e.toNat heLt).2.2.2.2.2.2.2.2.1
                    (vkab_u32_eq_nat hCk32 (by decide) hCk1) (vkab_u32_eq_u32 hVs32 hVe32 hVsEqVe)
              · fsteps_straight; fjump
                exact ⟨rfl, fun _ => vkab_u32_ne_u32 hVsNeVe⟩
            · fsteps_straight; fjump
              exact ⟨rfl, fun h1 => absurd h1 (vkab_u32_ne_nat hCk32 (by decide) hCkNe1)⟩
        · rw [vkab_bv64_ofNat_toNat hne, ← hle] at heDone
          have heEnd : e.toNat = sh.edges.length := by omega
          have hEdsOk : ∀ (ei : Nat) (hei : ei < sh.edges.length), _ :=
            fun ei hei => hEPrev ei (by omega)
          fsteps_straight
          floop_inv
            (inv := fun (hI, ()) ml =>
              m = ml ∧ ∃ (hhLe : hI.toNat ≤ sh.hes.length),
                ∀ (hi : Nat) (hhi : hi < hI.toNat),
                  let he := sh.hes[hi]'(Nat.lt_of_lt_of_le hhi hhLe)
                  let tw := sh.hes.getD he.twin default
                  he.twin < sh.hdr.nHes ∧ he.twin ≠ hi ∧ he.geomEdgeId < sh.hdr.nEdges ∧
                  he.sense ≤ 1 ∧ tw.twin = hi ∧ tw.geomEdgeId = he.geomEdgeId ∧
                  tw.sense = 1 - he.sense ∧ tw.shellId = he.shellId ∧
                  (if he.sense = 1 then hi = (sh.edges.getD he.geomEdgeId default).hePos
                   else hi = (sh.edges.getD he.geomEdgeId default).heNeg))
            (μ := fun (hI, ()) => sh.hes.length - hI.toNat)
          · fjump; exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩
          · rename_i ihH hhLe hHPrev
            fsteps_straight; fguard => hhLt hhDone
            · rw [vkab_bv64_ofNat_toNat hnh, ← hlh] at hhLt
              have hh1 := vkab_bv64_add1_toNat (x := hI) (by omega)
              rcases hHes hI.toNat hhLt with
                ⟨hGe32, hSn32, _, hTw32, _, _, hSh32, lGe, lSn, _, lTw, _, _, lSh⟩
              let he := sh.hes[hI.toNat]'hhLt
              rw [← vkab_bv64_mul_off hp hI 32] at lGe lSn lTw lSh
              fsteps_straight; apply vkab_wp_load32 lTw; fsteps_straight; apply vkab_wp_load32 lGe
              fsteps_straight; apply vkab_wp_load32 lSn
              fsteps_straight; fguard => hGe hTwLt
              · exact hF6.val fun h => by
                  have := (h.2.2.2 hI.toNat hhLt).1
                  rw [vkab_bv32_zext64_toNat _ hTw32, vkab_bv64_ofNat_toNat hnh] at hGe; omega
              fsteps_straight; fguard => hEq hTwNe
              · exact hF6.val fun h => (h.2.2.2 hI.toNat hhLt).2.1 (vkab_u32_eq_bv64 hTw32 hEq)
              fsteps_straight; fguard => hGe hGeLt
              · exact hF6.val fun h => by
                  have := (h.2.2.2 hI.toNat hhLt).2.2.1
                  rw [vkab_bv32_zext64_toNat _ hGe32, vkab_bv64_ofNat_toNat hne] at hGe; omega
              fsteps_straight; fguard => hGt hSnLe
              · exact hF6.val fun h => by
                  have := (h.2.2.2 hI.toNat hhLt).2.2.2.1
                  have := vkab_u32_gt_nat hSn32 hGt; omega
              have hTwN : he.twin < sh.hes.length := hlh.symm ▸ vkab_u32_lt_nat hTw32 hnh hTwLt
              have hGeN : (sh.hes[hI.toNat]'hhLt).geomEdgeId < sh.edges.length :=
                hle.symm ▸ vkab_u32_lt_nat hGe32 hne hGeLt
              have hSn1 := vkab_u32_le_nat hSn32 hSnLe
              rcases hHes he.twin hTwN with
                ⟨hTGe32, hTSn32, _, hTTw32, _, _, hTSh32, lTGe, lTSn, _, lTTw, _, _, lTSh⟩
              rw [← vkab_u32_mul_off hp he.twin 32 hTw32] at lTGe lTSn lTTw lTSh
              fsteps_straight; apply vkab_wp_load32 lTTw; fsteps_straight; fguard => hNe hTTwEq
              · exact hF6.val fun h => by
                  have := (h.2.2.2 hI.toNat hhLt).2.2.2.2.1
                  rw [vkab_getD_eq sh.hes hTwN] at this; exact vkab_u32_ne_bv64 hTTw32 hNe this
              fsteps_straight; apply vkab_wp_load32 lTGe; fsteps_straight; fguard => hNe hTGeEq
              · exact hF6.val fun h => by
                  have := (h.2.2.2 hI.toNat hhLt).2.2.2.2.2.1
                  rw [vkab_getD_eq sh.hes hTwN] at this; exact vkab_u32_ne_u32 hNe this
              have hSubSn : (1#64 - BitVec.setWidth 64 (BitVec.ofNat 32 he.sense)).toNat =
                  1 - he.sense := by
                rw [vkab_bv64_sub_toNat (by rw [vkab_bv32_zext64_toNat _ hSn32]; exact hSn1),
                  vkab_bv32_zext64_toNat _ hSn32]; rfl
              fsteps_straight; apply vkab_wp_load32 lTSn; fsteps_straight; fguard => hNe hTSnEq
              · exact hF6.val fun h => by
                  have := (h.2.2.2 hI.toNat hhLt).2.2.2.2.2.2.1
                  rw [vkab_getD_eq sh.hes hTwN] at this
                  exact hNe (BitVec.eq_of_toNat_eq
                    (by rw [vkab_bv32_zext64_toNat _ hTSn32, hSubSn, this]))
              fsteps_straight; apply vkab_wp_load32 lTSh; fsteps_straight; apply vkab_wp_load32 lSh
              fsteps_straight; fguard => hNe hTShEq
              · exact hF6.val fun h => by
                  have := (h.2.2.2 hI.toNat hhLt).2.2.2.2.2.2.2.1
                  rw [vkab_getD_eq sh.hes hTwN] at this; exact vkab_u32_ne_u32 hNe this
              obtain ⟨hEHp32, hEHn32, lEHp, lEHn⟩ :=
                vkab_edge_hes_ro (hEds (sh.hes[hI.toNat]'hhLt).geomEdgeId hGeN)
              rw [← vkab_u32_mul_off ep (sh.hes[hI.toNat]'hhLt).geomEdgeId 144 hGe32] at lEHp lEHn
              apply wp_join_group (ts := []) (P := fun () mx =>
                m = mx ∧
                if he.sense = 1 then hI.toNat = (sh.edges.getD he.geomEdgeId default).hePos
                else hI.toNat = (sh.edges.getD he.geomEdgeId default).heNeg)
              · rintro _Jsn ⟨⟩ _ ⟨rfl, hLinkOk⟩
                fsteps_straight; fjump
                · rw [show (hI + 1).toNat = hI.toNat + 1 from hh1]; omega
                · rw [show (hI + 1).toNat = hI.toNat + 1 from hh1]
                  refine ⟨rfl, by omega, fun hi hhi => ?_⟩
                  by_cases hhiEq : hi = hI.toNat
                  · subst hhiEq; rw [vkab_getD_eq sh.hes hTwN]
                    have hTSnN : (sh.hes[he.twin]'hTwN).sense = 1 - he.sense := by
                      have := congrArg BitVec.toNat hTSnEq
                      rwa [vkab_bv32_zext64_toNat _ hTSn32, hSubSn] at this
                    exact ⟨vkab_u32_lt_nat hTw32 hnh hTwLt, vkab_u32_ne_bv64 hTw32 hTwNe,
                      vkab_u32_lt_nat hGe32 hne hGeLt, hSn1,
                      vkab_u32_eq_bv64 hTTw32 hTTwEq, vkab_u32_eq_u32 hTGe32 hGe32 hTGeEq,
                      hTSnN, vkab_u32_eq_u32 hTSh32 hSh32 hTShEq, hLinkOk⟩
                  · exact hHPrev hi (by omega)
              · intro _Jsn _hJsn; fsteps_straight; fguard => hSn1Eq hSn1Ne
                · have hs1 : (sh.hes[hI.toNat]'hhLt).sense = 1 :=
                    vkab_u32_eq_nat hSn32 (by decide) hSn1Eq
                  fsteps_straight; apply vkab_wp_load32 lEHp; fsteps_straight; fguard => hNe hEq
                  · exact hF6.val fun h => by
                      have h1 := (h.2.2.2 hI.toNat hhLt).2.2.2.2.2.2.2.2
                      simp only [hs1, ↓reduceIte, vkab_getD_eq sh.edges hGeN] at h1
                      exact hNe (BitVec.eq_of_toNat_eq
                        (by rw [vkab_bv32_zext64_toNat _ hEHp32]; exact h1))
                  · fsteps_straight; fjump; refine ⟨rfl, ?_⟩
                    dsimp only [he]; simp only [hs1, ↓reduceIte, vkab_getD_eq sh.edges hGeN]
                    exact (vkab_u32_eq_bv64 hEHp32 hEq.symm).symm
                · have hs0 : (sh.hes[hI.toNat]'hhLt).sense ≠ 1 :=
                    vkab_u32_ne_nat hSn32 (by decide) hSn1Ne
                  fsteps_straight; apply vkab_wp_load32 lEHn; fsteps_straight; fguard => hNe hEq
                  · exact hF6.val fun h => by
                      have h1 := (h.2.2.2 hI.toNat hhLt).2.2.2.2.2.2.2.2
                      simp only [hs0, ↓reduceIte, vkab_getD_eq sh.edges hGeN] at h1
                      exact hNe (BitVec.eq_of_toNat_eq
                        (by rw [vkab_bv32_zext64_toNat _ hEHn32]; exact h1))
                  · fsteps_straight; fjump; refine ⟨rfl, ?_⟩
                    dsimp only [he]; simp only [hs0, ↓reduceIte, vkab_getD_eq sh.edges hGeN]
                    exact (vkab_u32_eq_bv64 hEHn32 hEq.symm).symm
            · rw [vkab_bv64_ofNat_toNat hnh, ← hlh] at hhDone
              have hhEnd : hI.toNat = sh.hes.length := by omega
              have hHesOk : ∀ (hi : Nat) (hhi : hi < sh.hes.length), _ :=
                fun hi hhi => hHPrev hi (by omega)
              have hWt : VkabShellWatertight sh := ⟨hLoopsOk, hSurfsOk, hEdsOk, hHesOk⟩
              exact hHold.val 1#64 (Or.inl rfl) ⟨fun _ => ⟨hWt, hFit⟩, fun _ => rfl⟩
                (fun hNot => absurd hFit hNot)

#assert_std3 vkab_check_shell_watertight_wp

end LeanQbe.T.Examples.BRep.Proofs
