/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.FreeformProd

/-!
# Arch-Free `Spec.XFree` Separation-Logic Contracts for Track D `NativeBRepFreeformProd`
  (`BRep/Spec/FreeformProd.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `14` pure-GPR dual-arch
(`Amd64` + `Arm64`) functions in `BRep/Src/FreeformProd.lean`:
1. `brep_ffp_cmp_mul_u64`
2. `brep_ffp_le_mul_iu`
3. `brep_ffp_floor_div`
4. `brep_ffp_ceil_div`
5. `brep_ffp_bernstein_scaled`
6. `brep_ffp_check_frame`
7. `brep_ffp_init_patch_meta`
8. `brep_ffp_compute_patch_aabb`
9. `brep_ffp_write_loft_col`
10. `brep_ffp_write_pipe_col`
11. `brep_ffp_extrude_bezier2d`
12. `brep_ffp_loft_ruled_and_cubic`
13. `brep_ffp_pipe_sweep_frames`
14. `brep_ffp_eval_bezier_surf_box`

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports, `0` cross-`Spec` imports,
`0` blanket `public section`, `100%` `@[expose]`, `[M7]`-prefixed).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Range Predicates & Basic Owned / Read-Only Heap Predicates -/

/-- Exact signed 64-bit two's-complement representability (`[-2^63, 2^63 - 1]`). -/
@[expose] public def ffpInI64 (v : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63

/-- Owned `n` contiguous writable 64-bit words starting at `p`. -/
@[expose] public def FfpWord64Slots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => (fun m => ∃ v : BitVec 64, cell64 p v m) ⋆ FfpWord64Slots (p + 8#64) n

/-- All 4 fields of `FfpRatPt3` lie in signed `i64`. -/
@[expose] public def FfpRatPt3InI64 (q : FfpRatPt3) : Prop :=
  ffpInI64 q.wx ∧ ffpInI64 q.wy ∧ ffpInI64 q.wz ∧ ffpInI64 q.w

/-- Owned 32-byte `BrepFfpRatPt3` at `p`. -/
@[expose] public def FfpRatPt3At (p : BitVec 64) (q : FfpRatPt3) : Mem 64 → Prop :=
  fun m =>
    FfpRatPt3InI64 q ∧
    array64 p
      [ BitVec.ofInt 64 q.wx, BitVec.ofInt 64 q.wy
      , BitVec.ofInt 64 q.wz, BitVec.ofInt 64 q.w ] m

/-- Writable 32-byte `BrepFfpRatPt3` slot at `p`. -/
@[expose] public def FfpRatPt3Slot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 4 ∧ array64 p ws m

/-- Owned contiguous array of `BrepFfpRatPt3` records (stride `32`). -/
@[expose] public def FfpRatPt3ArrayAt (p : BitVec 64) : List FfpRatPt3 → Mem 64 → Prop
  | [] => emp
  | q :: rest => FfpRatPt3At p q ⋆ FfpRatPt3ArrayAt (p + 32#64) rest

/-- Owned contiguous writable slots for `n` `BrepFfpRatPt3` records (stride `32`). -/
@[expose] public def FfpRatPt3Slots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => FfpRatPt3Slot p ⋆ FfpRatPt3Slots (p + 32#64) n

/-- Read-only 32-byte `BrepFfpRatPt3` at `p`. -/
@[expose] public def FfpRatPt3RoAt (p : BitVec 64) (q : FfpRatPt3) (m : Mem 64) : Prop :=
  FfpRatPt3InI64 q ∧
  loadVal m i64 p = some (BitVec.ofInt 64 q.wx) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 q.wy) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 q.wz) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 q.w)

/-- Read-only contiguous array of `BrepFfpRatPt3` records (stride `32`). -/
@[expose] public def FfpRatPt3RoArrayAt (p : BitVec 64) (qs : List FfpRatPt3)
    (m : Mem 64) : Prop :=
  qs.length < 2 ^ 30 ∧
  ∀ (i : Nat) (hi : i < qs.length),
    FfpRatPt3RoAt (p + BitVec.ofNat 64 (32 * i)) (qs[i]'hi) m

/-- All 4 fields of `FfpRatPt2` lie in signed `i64`. -/
@[expose] public def FfpRatPt2InI64 (q : FfpRatPt2) : Prop :=
  ffpInI64 q.wu ∧ ffpInI64 q.wv ∧ ffpInI64 q.w ∧ ffpInI64 q.pad

/-- Read-only 32-byte `BrepFfpRatPt2` at `p`. -/
@[expose] public def FfpRatPt2RoAt (p : BitVec 64) (q : FfpRatPt2) (m : Mem 64) : Prop :=
  FfpRatPt2InI64 q ∧
  loadVal m i64 p = some (BitVec.ofInt 64 q.wu) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 q.wv) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 q.w) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 q.pad)

/-- Read-only contiguous array of `BrepFfpRatPt2` records (stride `32`). -/
@[expose] public def FfpRatPt2RoArrayAt (p : BitVec 64) (qs : List FfpRatPt2)
    (m : Mem 64) : Prop :=
  qs.length < 2 ^ 30 ∧
  ∀ (i : Nat) (hi : i < qs.length),
    FfpRatPt2RoAt (p + BitVec.ofNat 64 (32 * i)) (qs[i]'hi) m

/-- All 8 fields of `FfpBox3` lie in signed `i64`. -/
@[expose] public def FfpBox3InI64 (b : FfpBox3) : Prop :=
  ffpInI64 b.xmin ∧ ffpInI64 b.xmax ∧ ffpInI64 b.ymin ∧ ffpInI64 b.ymax ∧
  ffpInI64 b.zmin ∧ ffpInI64 b.zmax ∧ ffpInI64 b.scaleDen ∧ ffpInI64 b.pad

/-- Owned 64-byte `BrepFfpBox3` at `p`. -/
@[expose] public def FfpBox3At (p : BitVec 64) (b : FfpBox3) : Mem 64 → Prop :=
  fun m =>
    FfpBox3InI64 b ∧
    array64 p
      [ BitVec.ofInt 64 b.xmin, BitVec.ofInt 64 b.xmax
      , BitVec.ofInt 64 b.ymin, BitVec.ofInt 64 b.ymax
      , BitVec.ofInt 64 b.zmin, BitVec.ofInt 64 b.zmax
      , BitVec.ofInt 64 b.scaleDen, BitVec.ofInt 64 b.pad ] m

/-- Writable 64-byte `BrepFfpBox3` slot at `p`. -/
@[expose] public def FfpBox3Slot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m

/-- Read-only 64-byte `BrepFfpBox3` at `p`. -/
@[expose] public def FfpBox3RoAt (p : BitVec 64) (b : FfpBox3) (m : Mem 64) : Prop :=
  FfpBox3InI64 b ∧
  loadVal m i64 p = some (BitVec.ofInt 64 b.xmin) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 b.xmax) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 b.ymin) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 b.ymax) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 b.zmin) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 b.zmax) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 b.scaleDen) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 b.pad)

/-- All 14 fields of `FfpFrame` lie in signed `i64`. -/
@[expose] public def FfpFrameInI64 (f : FfpFrame) : Prop :=
  ffpInI64 f.ox ∧ ffpInI64 f.oy ∧ ffpInI64 f.oz ∧
  ffpInI64 f.ux ∧ ffpInI64 f.uy ∧ ffpInI64 f.uz ∧
  ffpInI64 f.vx ∧ ffpInI64 f.vy ∧ ffpInI64 f.vz ∧
  ffpInI64 f.wx ∧ ffpInI64 f.wy ∧ ffpInI64 f.wz ∧
  ffpInI64 f.s ∧ ffpInI64 f.curvNum

/-- Read-only 112-byte `BrepFfpFrame` at `p`. -/
@[expose] public def FfpFrameRoAt (p : BitVec 64) (f : FfpFrame) (m : Mem 64) : Prop :=
  FfpFrameInI64 f ∧
  loadVal m i64 p = some (BitVec.ofInt 64 f.ox) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 f.oy) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 f.oz) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 f.ux) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 f.uy) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 f.uz) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 f.vx) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 f.vy) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 f.vz) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 f.wx) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 f.wy) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 f.wz) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 f.s) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 f.curvNum)

/-- Read-only contiguous array of `BrepFfpFrame` records (stride `112`). -/
@[expose] public def FfpFrameRoArrayAt (p : BitVec 64) (fs : List FfpFrame)
    (m : Mem 64) : Prop :=
  fs.length < 2 ^ 30 ∧
  ∀ (i : Nat) (hi : i < fs.length),
    FfpFrameRoAt (p + BitVec.ofNat 64 (112 * i)) (fs[i]'hi) m

/-- All 14 fields of `FfpBezier2DSeg` lie in range. -/
@[expose] public def FfpBezier2DSegInRange (s : FfpBezier2DSeg) : Prop :=
  ffpInI64 s.wu0 ∧ ffpInI64 s.wv0 ∧ ffpInI64 s.w0 ∧
  ffpInI64 s.wu1 ∧ ffpInI64 s.wv1 ∧ ffpInI64 s.w1 ∧
  ffpInI64 s.wu2 ∧ ffpInI64 s.wv2 ∧ ffpInI64 s.w2 ∧
  ffpInI64 s.wu3 ∧ ffpInI64 s.wv3 ∧ ffpInI64 s.w3 ∧
  s.segKind < 2 ^ 64 ∧ s.pad < 2 ^ 64

/-- Read-only 112-byte `BrepFfpBezier2DSeg` at `p`. -/
@[expose] public def FfpBezier2DSegRoAt (p : BitVec 64) (s : FfpBezier2DSeg)
    (m : Mem 64) : Prop :=
  FfpBezier2DSegInRange s ∧
  loadVal m i64 p = some (BitVec.ofInt 64 s.wu0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 s.wv0) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.w0) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.wu1) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.wv1) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.w1) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 s.wu2) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 s.wv2) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 s.w2) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 s.wu3) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 s.wv3) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 s.w3) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofNat 64 s.segKind) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofNat 64 s.pad)

/-- Read-only contiguous array of `BrepFfpBezier2DSeg` records (stride `112`). -/
@[expose] public def FfpBezier2DSegRoArrayAt (p : BitVec 64) (ss : List FfpBezier2DSeg)
    (m : Mem 64) : Prop :=
  ss.length < 2 ^ 30 ∧
  ∀ (i : Nat) (hi : i < ss.length),
    FfpBezier2DSegRoAt (p + BitVec.ofNat 64 (112 * i)) (ss[i]'hi) m

/-- Owned 64-byte `u64 knots[8]` array at `p`. -/
@[expose] public def FfpKnotsAt (p : BitVec 64) (ks : List Nat) : Mem 64 → Prop :=
  fun m =>
    ks.length = 8 ∧ (∀ k ∈ ks, k < 2 ^ 64) ∧
    array64 p (ks.map (BitVec.ofNat 64)) m

/-- Owned 64-byte patch header (`deg_u .. pad1`) at `p`. -/
@[expose] public def FfpPatchHdrAt (p : BitVec 64) (du dv pid nku nkv sf p0 p1 : Nat) :
    Mem 64 → Prop :=
  fun m =>
    du < 2 ^ 64 ∧ dv < 2 ^ 64 ∧ pid < 2 ^ 64 ∧ nku < 2 ^ 64 ∧ nkv < 2 ^ 64 ∧
    sf < 2 ^ 64 ∧ p0 < 2 ^ 64 ∧ p1 < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 du, BitVec.ofNat 64 dv, BitVec.ofNat 64 pid
      , BitVec.ofNat 64 nku, BitVec.ofNat 64 nkv, BitVec.ofNat 64 sf
      , BitVec.ofNat 64 p0, BitVec.ofNat 64 p1 ] m

/-- Owned 768-byte `BrepFfpPatch` at `p`, split into 5 frame-friendly sub-regions. -/
@[expose] public def FfpPatchAt (p : BitVec 64) (pt : FfpPatch) : Mem 64 → Prop :=
  fun m =>
    pt.ctrl.length = 16 ∧
    (FfpPatchHdrAt p pt.degU pt.degV pt.patchId pt.nKnotsU pt.nKnotsV
      pt.seamFlags pt.pad0 pt.pad1 ⋆
     FfpBox3At (p + 64#64) pt.aabb ⋆
     FfpKnotsAt (p + 128#64) pt.knotsU ⋆
     FfpKnotsAt (p + 192#64) pt.knotsV ⋆
     FfpRatPt3ArrayAt (p + 256#64) pt.ctrl) m

/-- Writable 768-byte `BrepFfpPatch` slot at `p`. -/
@[expose] public def FfpPatchSlot (p : BitVec 64) : Mem 64 → Prop :=
  FfpWord64Slots p 8 ⋆
  FfpBox3Slot (p + 64#64) ⋆
  FfpWord64Slots (p + 128#64) 8 ⋆
  FfpWord64Slots (p + 192#64) 8 ⋆
  FfpRatPt3Slots (p + 256#64) 16

/-- Owned contiguous array of `BrepFfpPatch` records (stride `768`). -/
@[expose] public def FfpPatchArrayAt (p : BitVec 64) : List FfpPatch → Mem 64 → Prop
  | [] => emp
  | pt :: rest => FfpPatchAt p pt ⋆ FfpPatchArrayAt (p + 768#64) rest

/-- Owned contiguous writable slots for `n` `BrepFfpPatch` records (stride `768`). -/
@[expose] public def FfpPatchSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => FfpPatchSlot p ⋆ FfpPatchSlots (p + 768#64) n

/-- Read-only 768-byte `BrepFfpPatch` at `p` (sufficient for `brep_ffp_eval_bezier_surf_box`). -/
@[expose] public def FfpPatchRoAt (p : BitVec 64) (pt : FfpPatch) (m : Mem 64) : Prop :=
  pt.degU < 2 ^ 64 ∧ pt.degV < 2 ^ 64 ∧ pt.knotsU.length = 8 ∧ pt.knotsV.length = 8 ∧
  pt.ctrl.length = 16 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 pt.degU) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 pt.degV) ∧
  FfpBox3RoAt (p + 64#64) pt.aabb m ∧
  FfpRatPt3RoArrayAt (p + 256#64) pt.ctrl m

/-- Owned 32-byte `BrepFfpPatchBuf` header at `p`. -/
@[expose] public def FfpPatchBufAt (p dstPtr : BitVec 64) (cap count pad : Nat) :
    Mem 64 → Prop :=
  fun m =>
    cap < 2 ^ 64 ∧ count < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
    array64 p [dstPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 count, BitVec.ofNat 64 pad] m

/-- Read-only 32-byte `BrepFfpExtrudeIn` descriptor at `p`. -/
@[expose] public def FfpExtrudeInRoAt (p wpPtr segsPtr : BitVec 64)
    (nSegs : Nat) (height : Int) (m : Mem 64) : Prop :=
  nSegs < 2 ^ 64 ∧ ffpInI64 height ∧
  loadVal m i64 p = some wpPtr ∧
  loadVal m i64 (p + 8#64) = some segsPtr ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 nSegs) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 height)

/-- Read-only 48-byte `BrepFfpLoftIn` descriptor at `p`. -/
@[expose] public def FfpLoftInRoAt (p stPtr : BitVec 64)
    (nStations nPts degU mode pad : Nat) (m : Mem 64) : Prop :=
  nStations < 2 ^ 64 ∧ nPts < 2 ^ 64 ∧ degU < 2 ^ 64 ∧ mode < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
  loadVal m i64 p = some stPtr ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 nStations) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 nPts) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 degU) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 mode) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 pad)

/-- Read-only 64-byte `BrepFfpPipeIn` descriptor at `p`. -/
@[expose] public def FfpPipeInRoAt (p frPtr prPtr : BitVec 64)
    (nFrames nProfPts degU curvDen mode pad : Nat) (m : Mem 64) : Prop :=
  nFrames < 2 ^ 64 ∧ nProfPts < 2 ^ 64 ∧ degU < 2 ^ 64 ∧
  curvDen < 2 ^ 64 ∧ mode < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
  loadVal m i64 p = some frPtr ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 nFrames) ∧
  loadVal m i64 (p + 16#64) = some prPtr ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 nProfPts) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 degU) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 curvDen) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 mode) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 pad)

/-- Read-only 48-byte `BrepFfpEvalIn` descriptor at `p`. -/
@[expose] public def FfpEvalInRoAt (p : BitVec 64) (inp : FfpEvalInModel) (m : Mem 64) : Prop :=
  inp.pu < 2 ^ 64 ∧ inp.qu < 2 ^ 64 ∧ inp.pv < 2 ^ 64 ∧ inp.qv < 2 ^ 64 ∧
  inp.checkAabb < 2 ^ 64 ∧ inp.pad < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 inp.pu) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 inp.qu) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 inp.pv) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 inp.qv) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 inp.checkAabb) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 inp.pad)

/-- Owned 96-byte `BrepFfpEvalOut` at `p`. -/
@[expose] public def FfpEvalOutAt (p : BitVec 64) (o : FfpEvalOutModel) : Mem 64 → Prop :=
  FfpRatPt3At p o.pt ⋆ FfpBox3At (p + 32#64) o.computedAabb

/-- Writable 96-byte `BrepFfpEvalOut` slot at `p`. -/
@[expose] public def FfpEvalOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  FfpRatPt3Slot p ⋆ FfpBox3Slot (p + 32#64)

/-! ## 2. Exit-Insensitive (`Spec.XFree`) Separation-Logic Specifications (All `14` Fns) -/

/-- Spec 1: `brep_ffp_cmp_mul_u64(a, b, c, d)` — exact 128-bit unsigned product compare. -/
@[expose] public def brepFfpCmpMulU64Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (a, b, c, d, ()) m Q _ =>
    let r : BitVec 64 :=
      if a.toNat * b.toNat < c.toNat * d.toNat then 1#64
      else if c.toNat * d.toNat < a.toNat * b.toNat then 2#64
      else 0#64
    Q (r, ()) m

/-- Spec 2: `brep_ffp_le_mul_iu(a, b, c, d)` — exact 128-bit `a * b ≤ c * d` (`b, d ≥ 1`). -/
@[expose] public def brepFfpLeMulIuSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (a, b, c, d, ()) m Q _ =>
    -(2 ^ 63 : Int) < a.toInt ∧ -(2 ^ 63 : Int) < c.toInt ∧
    1 ≤ b.toNat ∧ 1 ≤ d.toNat ∧
    let r : BitVec 64 :=
      if a.toInt * (b.toNat : Int) ≤ c.toInt * (d.toNat : Int) then 1#64 else 0#64
    Q (r, ()) m

/-- Spec 3: `brep_ffp_floor_div(v, d)` — exact `⌊v / d⌋`. -/
@[expose] public def brepFfpFloorDivSpec : Spec [i64, i64] [i64] :=
  fun (v, d, ()) m Q _ =>
    -(2 ^ 60 : Int) ≤ v.toInt ∧ v.toInt ≤ (2 ^ 60 : Int) ∧
    1 ≤ d.toNat ∧ d.toNat ≤ 2 ^ 30 ∧
    Q (BitVec.ofInt 64 (ffpFloorDiv v.toInt d.toNat), ()) m

/-- Spec 4: `brep_ffp_ceil_div(v, d)` — exact `⌈v / d⌉`. -/
@[expose] public def brepFfpCeilDivSpec : Spec [i64, i64] [i64] :=
  fun (v, d, ()) m Q _ =>
    -(2 ^ 60 : Int) ≤ v.toInt ∧ v.toInt ≤ (2 ^ 60 : Int) ∧
    1 ≤ d.toNat ∧ d.toNat ≤ 2 ^ 30 ∧
    Q (BitVec.ofInt 64 (ffpCeilDiv v.toInt d.toNat), ()) m

/-- Spec 5: `brep_ffp_bernstein_scaled(deg, idx, p, q)`. -/
@[expose] public def brepFfpBernsteinScaledSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (deg, idx, p, q, ()) m Q _ =>
    1 ≤ deg.toNat ∧ deg.toNat ≤ 3 ∧ idx.toNat ≤ deg.toNat ∧
    p.toNat ≤ q.toNat ∧ q.toNat ≤ ffpEvalDenMax ∧
    Q (BitVec.ofNat 64 (ffpBernsteinScaled deg.toNat idx.toNat p.toNat q.toNat), ()) m

/-- Spec 6: `brep_ffp_check_frame(f)`. -/
@[expose] public def brepFfpCheckFrameSpec : Spec [i64] [i64] :=
  fun (fPtr, ()) m Q _ =>
    ∃ (f : FfpFrame),
      FfpFrameRoAt fPtr f m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ FfpFrameOk f) →
        Q (rc, ()) m

/-- Spec 7: `brep_ffp_init_patch_meta(patch, du, dv, pid, sflags)`. -/
@[expose] public def brepFfpInitPatchMetaSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pPtr, du, dv, pid, sf, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      1 ≤ du.toNat ∧ du.toNat ≤ 3 ∧ 1 ≤ dv.toNat ∧ dv.toNat ≤ 3 ∧
      (FfpPatchSlot pPtr ⋆ R) m ∧
      ∀ m',
        (FfpPatchAt pPtr
          { degU := du.toNat, degV := dv.toNat, patchId := pid.toNat
            nKnotsU := 2 * (du.toNat + 1), nKnotsV := 2 * (dv.toNat + 1)
            seamFlags := sf.toNat, pad0 := 0, pad1 := 0
            aabb := { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0
                      scaleDen := 1, pad := 0 }
            knotsU := ffpClampedKnots du.toNat, knotsV := ffpClampedKnots dv.toNat
            ctrl := List.replicate 16 { wx := 0, wy := 0, wz := 0, w := 0 } } ⋆ R) m' →
        Q (1#64, ()) m'

/-- Spec 8: `brep_ffp_compute_patch_aabb(patch)`. -/
@[expose] public def brepFfpComputePatchAabbSpec : Spec [i64] [i64] :=
  fun (pPtr, ()) m Q _ =>
    ∃ (pt : FfpPatch) (R : Mem 64 → Prop),
      (FfpPatchAt pPtr pt ⋆ R) m ∧
      ∀ rc m',
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ FfpPatchValid pt) →
        (rc = 1#64 → (FfpPatchAt pPtr { pt with aabb := ffpComputePatchAabb pt } ⋆ R) m') →
        (rc ≠ 1#64 → (FfpPatchAt pPtr pt ⋆ R) m') →
        Q (rc, ()) m'

/-- Spec 9: `brep_ffp_write_loft_col(patch, col_u, inp, k, pt_idx)`. -/
@[expose] public def brepFfpWriteLoftColSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pPtr, colU, inpPtr, kBv, ptIdxBv, ()) m Q _ =>
    ∃ (stPtr : BitVec 64) (stations : List FfpRatPt3)
      (mSt nPts du mode pad : Nat) (ctrl0 : List FfpRatPt3) (R : Mem 64 → Prop),
      colU.toNat ≤ 3 ∧ 2 ≤ mSt ∧ mSt ≤ ffpMaxStations ∧
      3 ≤ nPts ∧ nPts ≤ ffpMaxLoopPts ∧ mode ≤ ffpModeCubic ∧
      kBv.toNat + 1 < mSt ∧ ptIdxBv.toNat < nPts ∧
      stations.length = mSt * nPts ∧
      (∀ q ∈ stations, FfpLoftPtValid q) ∧
      ctrl0.length = 16 ∧
      (FfpRatPt3ArrayAt (pPtr + 256#64) ctrl0 ⋆ R) m ∧
      (∀ mR, R mR → FfpLoftInRoAt inpPtr stPtr mSt nPts du mode pad mR ∧
        FfpRatPt3RoArrayAt stPtr stations mR) ∧
      let k := kBv.toNat
      let pi := ptIdxBv.toNat
      let km := if 0 < k then k - 1 else 0
      let kp2 := if k + 2 < mSt then k + 2 else mSt - 1
      let wOk : Prop :=
        mode = ffpModeRuled ∨
        (1 ≤ 6 * (stations.getD (k * nPts + pi) default).w +
            (stations.getD ((k + 1) * nPts + pi) default).w -
            (stations.getD (km * nPts + pi) default).w ∧
         1 ≤ 6 * (stations.getD ((k + 1) * nPts + pi) default).w +
            (stations.getD (k * nPts + pi) default).w -
            (stations.getD (kp2 * nPts + pi) default).w)
      let dv := if mode = ffpModeCubic then 3 else 1
      let ctrl1 : List FfpRatPt3 := (List.range 16).map fun c =>
        let a := c / 4
        let j := c % 4
        if a = colU.toNat ∧ j ≤ dv then
          ffpLoftColEntry stations mSt nPts mode k pi j
        else ctrl0.getD c default
      ∀ rc m',
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ wOk) →
        (rc = 1#64 → (FfpRatPt3ArrayAt (pPtr + 256#64) ctrl1 ⋆ R) m') →
        (rc ≠ 1#64 → (FfpRatPt3ArrayAt (pPtr + 256#64) ctrl0 ⋆ R) m') →
        Q (rc, ()) m'

/-- Spec 10: `brep_ffp_write_pipe_col(patch, col_u, inp, k, pt_idx)`. -/
@[expose] public def brepFfpWritePipeColSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pPtr, colU, inpPtr, kBv, ptIdxBv, ()) m Q _ =>
    ∃ (frPtr prPtr : BitVec 64) (frames : List FfpFrame) (profile : List FfpRatPt2)
      (du curvDen mode pad : Nat) (ctrl0 : List FfpRatPt3) (R : Mem 64 → Prop),
      colU.toNat ≤ 3 ∧ 2 ≤ frames.length ∧ frames.length ≤ ffpMaxStations ∧
      3 ≤ profile.length ∧ profile.length ≤ ffpMaxLoopPts ∧ mode ≤ ffpModeCubic ∧
      kBv.toNat + 1 < frames.length ∧ ptIdxBv.toNat < profile.length ∧
      (∀ fr ∈ frames, FfpFrameOk fr) ∧
      (∀ pr ∈ profile, FfpPipeProfPtValid pr) ∧
      ctrl0.length = 16 ∧
      (FfpRatPt3ArrayAt (pPtr + 256#64) ctrl0 ⋆ R) m ∧
      (∀ mR, R mR →
        FfpPipeInRoAt inpPtr frPtr prPtr frames.length profile.length du curvDen mode pad mR ∧
        FfpFrameRoArrayAt frPtr frames mR ∧ FfpRatPt2RoArrayAt prPtr profile mR) ∧
      let k := kBv.toNat
      let pi := ptIdxBv.toNat
      let km := if 0 < k then k - 1 else 0
      let kp2 := if k + 2 < frames.length then k + 2 else frames.length - 1
      let sts := ffpPipeStations frames profile
      let wOk : Prop :=
        mode = ffpModeRuled ∨
        (1 ≤ 6 * (frames.getD k default).s + (frames.getD (k + 1) default).s -
            (frames.getD km default).s ∧
         1 ≤ 6 * (frames.getD (k + 1) default).s + (frames.getD k default).s -
            (frames.getD kp2 default).s)
      let dv := if mode = ffpModeCubic then 3 else 1
      let ctrl1 : List FfpRatPt3 := (List.range 16).map fun c =>
        let a := c / 4
        let j := c % 4
        if a = colU.toNat ∧ j ≤ dv then
          ffpLoftColEntry sts frames.length profile.length mode k pi j
        else ctrl0.getD c default
      ∀ rc m',
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ wOk) →
        (rc = 1#64 → (FfpRatPt3ArrayAt (pPtr + 256#64) ctrl1 ⋆ R) m') →
        (rc ≠ 1#64 → (FfpRatPt3ArrayAt (pPtr + 256#64) ctrl0 ⋆ R) m') →
        Q (rc, ()) m'

/-- Spec 11 [EXPORT 1]: `brep_ffp_extrude_bezier2d(inp, out_buf)`. -/
@[expose] public def brepFfpExtrudeBezier2DSpec : Spec [i64, i64] [i64] :=
  fun (inpPtr, outPtr, ()) m Q _ =>
    ∃ (wpPtr segsPtr dstPtr : BitVec 64) (wp : FfpFrame) (segs : List FfpBezier2DSeg)
      (h : Int) (cap cnt0 pad0 : Nat) (R : Mem 64 → Prop),
      (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ FfpPatchSlots dstPtr cap ⋆ R) m ∧
      (∀ mR, R mR →
        FfpExtrudeInRoAt inpPtr wpPtr segsPtr segs.length h mR ∧
        FfpFrameRoAt wpPtr wp mR ∧ FfpBezier2DSegRoArrayAt segsPtr segs mR) ∧
      ∀ rc m',
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ FfpExtrudeValid wp segs h ∧ segs.length ≤ cap) →
        (rc = 1#64 →
          let ps := ffpExtrudePatches wp h segs
          (FfpPatchBufAt outPtr dstPtr cap ps.length pad0 ⋆
           FfpPatchArrayAt dstPtr ps ⋆
           FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * ps.length)) (cap - ps.length) ⋆ R) m') →
        (rc ≠ 1#64 →
          ∃ cnt1, (FfpPatchBufAt outPtr dstPtr cap cnt1 pad0 ⋆
            FfpPatchSlots dstPtr cap ⋆ R) m') →
        Q (rc, ()) m'

/-- Spec 12 [EXPORT 2]: `brep_ffp_loft_ruled_and_cubic(inp, out_buf)`. -/
@[expose] public def brepFfpLoftRuledAndCubicSpec : Spec [i64, i64] [i64] :=
  fun (inpPtr, outPtr, ()) m Q _ =>
    ∃ (stPtr dstPtr : BitVec 64) (stations : List FfpRatPt3)
      (mSt nPts du mode pad cap cnt0 pad0 : Nat) (R : Mem 64 → Prop),
      stations.length = mSt * nPts ∧
      (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ FfpPatchSlots dstPtr cap ⋆ R) m ∧
      (∀ mR, R mR →
        FfpLoftInRoAt inpPtr stPtr mSt nPts du mode pad mR ∧
        FfpRatPt3RoArrayAt stPtr stations mR) ∧
      ∀ rc m',
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ FfpLoftValid stations mSt nPts du mode ∧
          (mSt - 1) * ffpLoopSegCount nPts du ≤ cap) →
        (rc = 1#64 →
          let ps := ffpLoftPatches stations mSt nPts du mode
          (FfpPatchBufAt outPtr dstPtr cap ps.length pad0 ⋆
           FfpPatchArrayAt dstPtr ps ⋆
           FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * ps.length)) (cap - ps.length) ⋆ R) m') →
        (rc ≠ 1#64 →
          ∃ cnt1, (FfpPatchBufAt outPtr dstPtr cap cnt1 pad0 ⋆
            FfpPatchSlots dstPtr cap ⋆ R) m') →
        Q (rc, ()) m'

/-- Spec 13 [EXPORT 3]: `brep_ffp_pipe_sweep_frames(inp, out_buf)`. -/
@[expose] public def brepFfpPipeSweepFramesSpec : Spec [i64, i64] [i64] :=
  fun (inpPtr, outPtr, ()) m Q _ =>
    ∃ (frPtr prPtr dstPtr : BitVec 64) (frames : List FfpFrame) (profile : List FfpRatPt2)
      (du curvDen mode pad cap cnt0 pad0 : Nat) (R : Mem 64 → Prop),
      (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ FfpPatchSlots dstPtr cap ⋆ R) m ∧
      (∀ mR, R mR →
        FfpPipeInRoAt inpPtr frPtr prPtr frames.length profile.length du curvDen mode pad mR ∧
        FfpFrameRoArrayAt frPtr frames mR ∧ FfpRatPt2RoArrayAt prPtr profile mR) ∧
      ∀ rc m',
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64 ∨ rc = 7#64) →
        (rc = 1#64 ↔ FfpPipeValid frames profile du curvDen mode ∧
          (frames.length - 1) * ffpLoopSegCount profile.length du ≤ cap) →
        (rc = 1#64 →
          let ps := ffpPipePatches frames profile du mode
          (FfpPatchBufAt outPtr dstPtr cap ps.length pad0 ⋆
           FfpPatchArrayAt dstPtr ps ⋆
           FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * ps.length)) (cap - ps.length) ⋆ R) m') →
        (rc ≠ 1#64 →
          ∃ cnt1, (FfpPatchBufAt outPtr dstPtr cap cnt1 pad0 ⋆
            FfpPatchSlots dstPtr cap ⋆ R) m') →
        Q (rc, ()) m'

/-- Spec 14 [EXPORT 4]: `brep_ffp_eval_bezier_surf_box(patch, inp, out)`. -/
@[expose] public def brepFfpEvalBezierSurfBoxSpec : Spec [i64, i64, i64] [i64] :=
  fun (pPtr, inpPtr, outPtr, ()) m Q _ =>
    ∃ (pt : FfpPatch) (inp : FfpEvalInModel) (R : Mem 64 → Prop),
      (FfpEvalOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → FfpPatchRoAt pPtr pt mR ∧ FfpEvalInRoAt inpPtr inp mR) ∧
      ∀ rc m',
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ FfpEvalOk pt inp) →
        (rc = 1#64 →
          let outM : FfpEvalOutModel :=
            { pt := ffpEvalPatchPt pt inp.pu inp.qu inp.pv inp.qv
              computedAabb := ffpComputePatchAabb pt }
          (FfpEvalOutAt outPtr outM ⋆ R) m') →
        (rc ≠ 1#64 → (FfpEvalOutSlot outPtr ⋆ R) m') →
        Q (rc, ()) m'

/-! ## 3. Canonical `SpecEntry` Table (`14` Pure-GPR Functions) -/

@[expose] public def brepFreeformProdSpecs : List SpecEntry :=
  [ ⟨"brep_ffp_cmp_mul_u64", [i64, i64, i64, i64], [i64], brepFfpCmpMulU64Spec, false⟩
  , ⟨"brep_ffp_le_mul_iu", [i64, i64, i64, i64], [i64], brepFfpLeMulIuSpec, false⟩
  , ⟨"brep_ffp_floor_div", [i64, i64], [i64], brepFfpFloorDivSpec, false⟩
  , ⟨"brep_ffp_ceil_div", [i64, i64], [i64], brepFfpCeilDivSpec, false⟩
  , ⟨"brep_ffp_bernstein_scaled", [i64, i64, i64, i64], [i64], brepFfpBernsteinScaledSpec, false⟩
  , ⟨"brep_ffp_check_frame", [i64], [i64], brepFfpCheckFrameSpec, false⟩
  , ⟨"brep_ffp_init_patch_meta", [i64, i64, i64, i64, i64], [i64],
      brepFfpInitPatchMetaSpec, false⟩
  , ⟨"brep_ffp_compute_patch_aabb", [i64], [i64], brepFfpComputePatchAabbSpec, false⟩
  , ⟨"brep_ffp_write_loft_col", [i64, i64, i64, i64, i64], [i64], brepFfpWriteLoftColSpec, false⟩
  , ⟨"brep_ffp_write_pipe_col", [i64, i64, i64, i64, i64], [i64], brepFfpWritePipeColSpec, false⟩
  , ⟨"brep_ffp_extrude_bezier2d", [i64, i64], [i64], brepFfpExtrudeBezier2DSpec, false⟩
  , ⟨"brep_ffp_loft_ruled_and_cubic", [i64, i64], [i64], brepFfpLoftRuledAndCubicSpec, false⟩
  , ⟨"brep_ffp_pipe_sweep_frames", [i64, i64], [i64], brepFfpPipeSweepFramesSpec, false⟩
  , ⟨"brep_ffp_eval_bezier_surf_box", [i64, i64, i64], [i64],
      brepFfpEvalBezierSurfBoxSpec, false⟩
  ]

end LeanQbe.T.Examples.BRep.Spec
