/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.HelixSweep

/-!
# Arch-Free `Spec.XFree` Total-Correctness Separation-Logic Contracts for `NativeBRepHelixSweep`
  (`BRep/Spec/HelixSweep.lean`)

Exit-insensitive (`Spec.XFree`) total-correctness separation-logic contracts for all `16`
pure-GPR dual-arch (`Amd64` + `Arm64`) functions in `BRep/Src/HelixSweep.lean`:
* Every exported function proves a **two-way biconditional** (`rc = 1#64 ↔ ValidInput`) with
  explicit frame `R`, establishing BOTH soundness AND total completeness (every valid bounded
  input provably returns `1#64` and writes the exact certified output!).

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports, `0` cross-`Spec` imports,
`0` blanket `public section`, `<= 12` conjuncts per `pre`/`post`, all public decls prefixed
`hxs*` / `Hxs*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Slot & Read-Only / Owned Memory Predicates -/

/-- Exact contiguous `n`-word `u64` writable slot array at `p`. -/
@[expose] public def HxsWord64Slots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => (fun m => ∃ w : BitVec 64, cell64 p w m) ⋆ HxsWord64Slots (p + 8#64) n

/-- Contiguous owned list of fixed-stride elements. -/
@[expose] public def HxsArrayAt {α : Type} (stride : Nat) (elemAt : BitVec 64 → α → Mem 64 → Prop)
    (base : BitVec 64) : List α → Mem 64 → Prop
  | [] => emp
  | x :: xs => elemAt base x ⋆ HxsArrayAt stride elemAt (base + BitVec.ofNat 64 stride) xs

/-- Read-only 104-byte `BrepHxsFrame` at `p`. -/
@[expose] public def HxsFrameRoAt (p : BitVec 64) (f : HxsFrameModel) (m : Mem 64) : Prop :=
  hxsInI64 f.ox ∧ hxsInI64 f.oy ∧ hxsInI64 f.oz ∧
  hxsInI64 f.ux ∧ hxsInI64 f.uy ∧ hxsInI64 f.uz ∧
  hxsInI64 f.vx ∧ hxsInI64 f.vy ∧ hxsInI64 f.vz ∧
  hxsInI64 f.wx ∧ hxsInI64 f.wy ∧ hxsInI64 f.wz ∧ hxsInI64 f.frameScale ∧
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
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 f.frameScale)

/-- Read-only 160-byte `BrepHxsSpec` at `p`. -/
@[expose] public def HxsSpecRoAt (p : BitVec 64) (s : HxsSpecModel) (m : Mem 64) : Prop :=
  HxsFrameRoAt p s.frame m ∧
  hxsInI64 s.radius ∧ hxsInI64 s.pitch ∧ hxsInI64 s.nQuarters ∧
  hxsInI64 s.handedness ∧ hxsInI64 s.profileRMin ∧ hxsInI64 s.profileRMax ∧
  hxsInI64 s.profileZHeight ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 s.radius) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 s.pitch) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 s.nQuarters) ∧
  loadVal m i64 (p + 128#64) = some (BitVec.ofInt 64 s.handedness) ∧
  loadVal m i64 (p + 136#64) = some (BitVec.ofInt 64 s.profileRMin) ∧
  loadVal m i64 (p + 144#64) = some (BitVec.ofInt 64 s.profileRMax) ∧
  loadVal m i64 (p + 152#64) = some (BitVec.ofInt 64 s.profileZHeight)

/-- Owned 32-byte `BrepHxsCert` at `p`. -/
@[expose] public def HxsCertAt (p : BitVec 64) (c : HxsCertModel) : Mem 64 → Prop :=
  fun m =>
    hxsInI64 c.rInner ∧ hxsInI64 c.rOuter ∧
    hxsInI64 c.pitchClearance ∧ hxsInI64 c.totalAxial4 ∧
    (cell64 p (BitVec.ofInt 64 c.rInner) ⋆
     cell64 (p + 8#64) (BitVec.ofInt 64 c.rOuter) ⋆
     cell64 (p + 16#64) (BitVec.ofInt 64 c.pitchClearance) ⋆
     cell64 (p + 24#64) (BitVec.ofInt 64 c.totalAxial4)) m

/-- Read-only 32-byte `BrepHxsCtrlPt` at `p`. -/
@[expose] public def HxsCtrlPtRoAt (p : BitVec 64) (pt : HxsCtrlPtModel) (m : Mem 64) : Prop :=
  hxsInI64 pt.wx ∧ hxsInI64 pt.wy ∧ hxsInI64 pt.wz ∧ hxsInI64 pt.w ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pt.wx) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pt.wy) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 pt.wz) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 pt.w)

/-- Owned 32-byte `BrepHxsCtrlPt` at `p`. -/
@[expose] public def HxsCtrlPtAt (p : BitVec 64) (pt : HxsCtrlPtModel) : Mem 64 → Prop :=
  fun m =>
    hxsInI64 pt.wx ∧ hxsInI64 pt.wy ∧ hxsInI64 pt.wz ∧ hxsInI64 pt.w ∧
    (cell64 p (BitVec.ofInt 64 pt.wx) ⋆
     cell64 (p + 8#64) (BitVec.ofInt 64 pt.wy) ⋆
     cell64 (p + 16#64) (BitVec.ofInt 64 pt.wz) ⋆
     cell64 (p + 24#64) (BitVec.ofInt 64 pt.w)) m

/-- Read-only 56-byte `BrepHxsBox3` at `p`. -/
@[expose] public def HxsBox3RoAt (p : BitVec 64) (b : HxsBox3Model) (m : Mem 64) : Prop :=
  hxsInI64 b.xmin ∧ hxsInI64 b.xmax ∧ hxsInI64 b.ymin ∧ hxsInI64 b.ymax ∧
  hxsInI64 b.zmin ∧ hxsInI64 b.zmax ∧ hxsInI64 b.scaleDen ∧
  loadVal m i64 p = some (BitVec.ofInt 64 b.xmin) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 b.xmax) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 b.ymin) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 b.ymax) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 b.zmin) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 b.zmax) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 b.scaleDen)

/-- Owned 48-byte `xmin..zmax` prefix of `BrepHxsBox3` at `p` (before `scale_den`). -/
@[expose] public def HxsBox3BoundsAt (p : BitVec 64) (b : HxsBox3Model) : Mem 64 → Prop :=
  fun m =>
    hxsInI64 b.xmin ∧ hxsInI64 b.xmax ∧ hxsInI64 b.ymin ∧ hxsInI64 b.ymax ∧
    hxsInI64 b.zmin ∧ hxsInI64 b.zmax ∧
    (cell64 p (BitVec.ofInt 64 b.xmin) ⋆
     cell64 (p + 8#64) (BitVec.ofInt 64 b.xmax) ⋆
     cell64 (p + 16#64) (BitVec.ofInt 64 b.ymin) ⋆
     cell64 (p + 24#64) (BitVec.ofInt 64 b.ymax) ⋆
     cell64 (p + 32#64) (BitVec.ofInt 64 b.zmin) ⋆
     cell64 (p + 40#64) (BitVec.ofInt 64 b.zmax)) m

/-- Owned 56-byte `BrepHxsBox3` at `p`. -/
@[expose] public def HxsBox3At (p : BitVec 64) (b : HxsBox3Model) : Mem 64 → Prop :=
  fun m =>
    hxsInI64 b.scaleDen ∧
    (HxsBox3BoundsAt p b ⋆ cell64 (p + 48#64) (BitVec.ofInt 64 b.scaleDen)) m

/-- Owned 208-byte `BrepHxsQuarterArc` at `p`. -/
@[expose] public def HxsQuarterArcAt (p : BitVec 64) (a : HxsQuarterArcModel) : Mem 64 → Prop :=
  fun m =>
    a.pts.length = 4 ∧ hxsInI64 a.quarterIdx ∧ hxsInI64 a.zStart4 ∧ hxsInI64 a.zEnd4 ∧
    (HxsArrayAt 32 HxsCtrlPtAt p a.pts ⋆
     HxsBox3At (p + 128#64) a.aabb ⋆
     cell64 (p + 184#64) (BitVec.ofInt 64 a.quarterIdx) ⋆
     cell64 (p + 192#64) (BitVec.ofInt 64 a.zStart4) ⋆
     cell64 (p + 200#64) (BitVec.ofInt 64 a.zEnd4)) m

/-- Read-only 80-byte `BrepHxsProfile` at `p`. -/
@[expose] public def HxsProfileRoAt (p : BitVec 64) (pr : HxsProfileModel) (m : Mem 64) : Prop :=
  pr.profileKind < 2 ^ 64 ∧
  hxsInI64 pr.wr0 ∧ hxsInI64 pr.wz0 ∧ hxsInI64 pr.wp0 ∧
  hxsInI64 pr.wr1 ∧ hxsInI64 pr.wz1 ∧ hxsInI64 pr.wp1 ∧
  hxsInI64 pr.wr2 ∧ hxsInI64 pr.wz2 ∧ hxsInI64 pr.wp2 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 pr.profileKind) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pr.wr0) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 pr.wz0) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 pr.wp0) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 pr.wr1) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 pr.wz1) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 pr.wp1) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 pr.wr2) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 pr.wz2) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 pr.wp2)

/-- Read-only 480-byte `BrepHxsThreadPatch` at `p`. -/
@[expose] public def HxsThreadPatchRoAt (p : BitVec 64) (tp : HxsThreadPatchModel)
    (m : Mem 64) : Prop :=
  tp.pts.length = 12 ∧
  hxsInI64 tp.quarterIdx ∧ hxsInI64 tp.zStart48 ∧ hxsInI64 tp.zMin48 ∧
  hxsInI64 tp.zMax48 ∧ hxsInI64 tp.pitchClearance48 ∧
  (∀ (k : Nat) (hk : k < tp.pts.length),
    HxsCtrlPtRoAt (p + BitVec.ofNat 64 (32 * k)) (tp.pts[k]'hk) m) ∧
  HxsBox3RoAt (p + 384#64) tp.aabb m ∧
  loadVal m i64 (p + 440#64) = some (BitVec.ofInt 64 tp.quarterIdx) ∧
  loadVal m i64 (p + 448#64) = some (BitVec.ofInt 64 tp.zStart48) ∧
  loadVal m i64 (p + 456#64) = some (BitVec.ofInt 64 tp.zMin48) ∧
  loadVal m i64 (p + 464#64) = some (BitVec.ofInt 64 tp.zMax48) ∧
  loadVal m i64 (p + 472#64) = some (BitVec.ofInt 64 tp.pitchClearance48)

/-- Owned 480-byte `BrepHxsThreadPatch` at `p`. -/
@[expose] public def HxsThreadPatchAt (p : BitVec 64) (tp : HxsThreadPatchModel) :
    Mem 64 → Prop :=
  fun m =>
    tp.pts.length = 12 ∧
    hxsInI64 tp.quarterIdx ∧ hxsInI64 tp.zStart48 ∧ hxsInI64 tp.zMin48 ∧
    hxsInI64 tp.zMax48 ∧ hxsInI64 tp.pitchClearance48 ∧
    (HxsArrayAt 32 HxsCtrlPtAt p tp.pts ⋆
     HxsBox3At (p + 384#64) tp.aabb ⋆
     cell64 (p + 440#64) (BitVec.ofInt 64 tp.quarterIdx) ⋆
     cell64 (p + 448#64) (BitVec.ofInt 64 tp.zStart48) ⋆
     cell64 (p + 456#64) (BitVec.ofInt 64 tp.zMin48) ⋆
     cell64 (p + 464#64) (BitVec.ofInt 64 tp.zMax48) ⋆
     cell64 (p + 472#64) (BitVec.ofInt 64 tp.pitchClearance48)) m

/-- Read-only 144-byte `BrepHxsTwistSpec` at `p`. -/
@[expose] public def HxsTwistSpecRoAt (p : BitVec 64) (t : HxsTwistSpecModel) (m : Mem 64) : Prop :=
  HxsFrameRoAt p t.frame m ∧
  hxsInI64 t.zBase ∧ hxsInI64 t.height ∧ hxsInI64 t.twistNum ∧ hxsInI64 t.twistDen ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 t.zBase) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 t.height) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 t.twistNum) ∧
  loadVal m i64 (p + 128#64) = some (BitVec.ofInt 64 t.twistDen)

/-- Read-only 32-byte `BrepHxsSeg2` at `p`. -/
@[expose] public def HxsSeg2RoAt (p : BitVec 64) (g : HxsSeg2Model) (m : Mem 64) : Prop :=
  hxsInI64 g.x0 ∧ hxsInI64 g.y0 ∧ hxsInI64 g.x1 ∧ hxsInI64 g.y1 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 g.x0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 g.y0) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 g.x1) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 g.y1)

/-- Owned 272-byte `BrepHxsTwistPatch` at `p`. -/
@[expose] public def HxsTwistPatchAt (p : BitVec 64) (tp : HxsTwistPatchModel) : Mem 64 → Prop :=
  fun m =>
    tp.pts.length = 6 ∧ hxsInI64 tp.r0Sq ∧ hxsInI64 tp.r1Sq ∧ hxsInI64 tp.zTop ∧
    (HxsArrayAt 32 HxsCtrlPtAt p tp.pts ⋆
     HxsBox3At (p + 192#64) tp.aabb ⋆
     cell64 (p + 248#64) (BitVec.ofInt 64 tp.r0Sq) ⋆
     cell64 (p + 256#64) (BitVec.ofInt 64 tp.r1Sq) ⋆
     cell64 (p + 264#64) (BitVec.ofInt 64 tp.zTop)) m

/-- Owned 80-byte `BrepHxsAssemblyCert` at `p`. -/
@[expose] public def HxsAssemblyCertAt (p : BitVec 64) (c : HxsAssemblyCertModel) :
    Mem 64 → Prop :=
  fun m =>
    c.nPatches < 2 ^ 64 ∧ c.nSeamsOk < 2 ^ 64 ∧ c.nTurnGapsOk < 2 ^ 64 ∧
    (HxsBox3At p c.globalAabb ⋆
     cell64 (p + 56#64) (BitVec.ofNat 64 c.nPatches) ⋆
     cell64 (p + 64#64) (BitVec.ofNat 64 c.nSeamsOk) ⋆
     cell64 (p + 72#64) (BitVec.ofNat 64 c.nTurnGapsOk)) m

/-- Read-only array of `ps.length` `BrepHxsThreadPatch` structs at `base` (stride 480 B). -/
@[expose] public def HxsPatchArrayRoAt (base : BitVec 64) (ps : List HxsThreadPatchModel)
    (m : Mem 64) : Prop :=
  ps.length < 2 ^ 54 ∧
  ∀ (q : Nat) (hq : q < ps.length),
    HxsThreadPatchRoAt (base + BitVec.ofNat 64 (480 * q)) (ps[q]'hq) m

/-- Owned `BrepHxsThreadPatch` column slots for `j ∈ {0, 1, 2}` (`pts[j + 3*i]`). -/
@[expose] public def HxsColSlotsAt (base : BitVec 64) (j : Nat) (wr wz wp : Int) : Mem 64 → Prop :=
  fun m =>
    hxsInI64 wr ∧ hxsInI64 wz ∧ hxsInI64 wp ∧
    ((cell64 (base + BitVec.ofNat 64 (32 * j)) (BitVec.ofInt 64 wr) ⋆
      cell64 (base + BitVec.ofNat 64 (32 * j) + 8#64) (BitVec.ofInt 64 wz) ⋆
      (fun m0 => ∃ w0 : BitVec 64, cell64 (base + BitVec.ofNat 64 (32 * j) + 16#64) w0 m0) ⋆
      cell64 (base + BitVec.ofNat 64 (32 * j) + 24#64) (BitVec.ofInt 64 wp)) ⋆
     HxsWord64Slots (base + BitVec.ofNat 64 (32 * (3 + j))) 4 ⋆
     HxsWord64Slots (base + BitVec.ofNat 64 (32 * (6 + j))) 4 ⋆
     HxsWord64Slots (base + BitVec.ofNat 64 (32 * (9 + j))) 4) m

/-- Owned written column `j ∈ {0, 1, 2}` of a `BrepHxsThreadPatch`. -/
@[expose] public def HxsColWrittenAt (base : BitVec 64) (j : Nat) (s : HxsSpecModel)
    (q : Nat) (wr wz wp : Int) : Mem 64 → Prop :=
  HxsCtrlPtAt (base + BitVec.ofNat 64 (32 * j)) (hxsHelixPt s q 0 wr wz wp) ⋆
  HxsCtrlPtAt (base + BitVec.ofNat 64 (32 * (3 + j))) (hxsHelixPt s q 1 wr wz wp) ⋆
  HxsCtrlPtAt (base + BitVec.ofNat 64 (32 * (6 + j))) (hxsHelixPt s q 2 wr wz wp) ⋆
  HxsCtrlPtAt (base + BitVec.ofNat 64 (32 * (9 + j))) (hxsHelixPt s q 3 wr wz wp)

/-- Box after accumulating one swept column `j` (`i = 0..3`). -/
@[expose] public def hxsBoxAfterCol (s : HxsSpecModel) (q : Nat) (wr wz wp : Int)
    (isFirstCol : Bool) (b0 : HxsBox3Model) : HxsBox3Model :=
  let mj := hxsWpMul12 wp
  let p0 := hxsHelixPt s q 0 wr wz wp
  let p1 := hxsHelixPt s q 1 wr wz wp
  let p2 := hxsHelixPt s q 2 wr wz wp
  let p3 := hxsHelixPt s q 3 wr wz wp
  let b1 := if isFirstCol then hxsBoxInit p0 (hxsBasisMul12 q 0 * mj) b0.scaleDen
            else hxsBoxStep b0 p0 (hxsBasisMul12 q 0 * mj)
  let b2 := hxsBoxStep b1 p1 (hxsBasisMul12 q 1 * mj)
  let b3 := hxsBoxStep b2 p2 (hxsBasisMul12 q 2 * mj)
  hxsBoxStep b3 p3 (hxsBasisMul12 q 3 * mj)

/-! ## 2. Total-Correctness `Spec.XFree` Function Contracts (All `16` Functions) -/

/-- Spec 1: `brep_hxs_check_frame(f)` — exact right-handed scaled orthonormal frame validator. -/
@[expose] public def hxsCheckFrameSpec : Spec [i64] [i64] :=
  fun (fPtr, ()) m Q _ =>
    (fPtr = 0#64 ∧ Q (3#64, ()) m) ∨
    (∃ f : HxsFrameModel,
      fPtr ≠ 0#64 ∧ HxsFrameRoAt fPtr f m ∧
      ∀ rc : BitVec 64, (rc = 1#64 ↔ HxsFrameValid f) → Q (rc, ()) m)

/-- Spec 2: `brep_hxs_spec_valid(spec)` — exact helix specification validator. -/
@[expose] public def hxsSpecValidSpec : Spec [i64] [i64] :=
  fun (sPtr, ()) m Q _ =>
    (sPtr = 0#64 ∧ Q (3#64, ()) m) ∨
    (∃ s : HxsSpecModel,
      sPtr ≠ 0#64 ∧ HxsSpecRoAt sPtr s m ∧
      ∀ rc : BitVec 64, (rc = 1#64 ↔ HxsSpecValid s) → Q (rc, ()) m)

/-- Spec 3 (**[EXPORT 1]**): `brep_hxs_check_helix_params(spec, out_cert)`. -/
@[expose] public def hxsCheckHelixParamsSpec : Spec [i64, i64] [i64] :=
  fun (sPtr, outPtr, ()) m Q _ =>
    ((sPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (∃ (s : HxsSpecModel) (R : Mem 64 → Prop),
      sPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      (HxsWord64Slots outPtr 4 ⋆ R) m ∧
      (∀ mR, R mR → HxsSpecRoAt sPtr s mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ↔ HxsSpecValid s) →
        (rc = 1#64 → (HxsCertAt outPtr (hxsCertOfSpec s) ⋆ R) m') →
        (rc ≠ 1#64 → (HxsWord64Slots outPtr 4 ⋆ R) m') →
        Q (rc, ()) m')

/-- Spec 4: `brep_hxs_helix_pt(spec, q, k, io_pt)` — exact in-place control-point emitter. -/
@[expose] public def hxsHelixPtSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (sPtr, qBv, kBv, ptPtr, ()) m Q _ =>
    ∃ (s : HxsSpecModel) (q k : Nat) (wr wz wp : Int) (R : Mem 64 → Prop),
      qBv = BitVec.ofNat 64 q ∧ kBv = BitVec.ofNat 64 k ∧
      HxsSpecValid s ∧ (q : Int) < s.nQuarters ∧ k < 4 ∧
      HxsProfPtValid s wr wz wp ∧
      (HxsCtrlPtAt ptPtr { wx := wr, wy := wz, wz := 0, w := wp } ⋆ R) m ∧
      (∀ mR, R mR → HxsSpecRoAt sPtr s mR) ∧
      ∀ m', (HxsCtrlPtAt ptPtr (hxsHelixPt s q k wr wz wp) ⋆ R) m' → Q (1#64, ()) m'

/-- Spec 5: `brep_hxs_aabb_update(box, pt, mul, is_first)` — exact scaled convex-hull step. -/
@[expose] public def hxsAabbUpdateSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (boxPtr, ptPtr, mulBv, firstBv, ()) m Q _ =>
    ∃ (pt : HxsCtrlPtModel) (mul : Int) (R : Mem 64 → Prop),
      mulBv = BitVec.ofInt 64 mul ∧
      hxsInI64 (pt.wx * mul) ∧ hxsInI64 (pt.wy * mul) ∧ hxsInI64 (pt.wz * mul) ∧
      (∀ mR, R mR → HxsCtrlPtRoAt ptPtr pt mR) ∧
      ((firstBv ≠ 0#64 ∧
        (HxsWord64Slots boxPtr 6 ⋆ R) m ∧
        ∀ m', (HxsBox3BoundsAt boxPtr (hxsBoxInit pt mul 1) ⋆ R) m' → Q (1#64, ()) m') ∨
       (∃ b : HxsBox3Model,
        firstBv = 0#64 ∧
        (HxsBox3BoundsAt boxPtr b ⋆ R) m ∧
        ∀ m', (HxsBox3BoundsAt boxPtr (hxsBoxStep b pt mul) ⋆ R) m' → Q (1#64, ()) m'))

/-- Spec 6: `brep_hxs_basis_mul12(odd, k)` — exact multiplier `12 / wk`. -/
@[expose] public def hxsBasisMul12Spec : Spec [i64, i64] [i64] :=
  fun (oddBv, kBv, ()) m Q _ =>
    ∃ q k : Nat,
      oddBv = BitVec.ofNat 64 (q % 2) ∧ kBv = BitVec.ofNat 64 k ∧ k < 4 ∧
      Q (BitVec.ofInt 64 (hxsBasisMul12 q k), ()) m

/-- Spec 7 (**[EXPORT 2]**): `brep_hxs_gen_helix_quarter_arc(spec, quarter_idx, out_arc)`. -/
@[expose] public def hxsGenHelixQuarterArcSpec : Spec [i64, i64, i64] [i64] :=
  fun (sPtr, qBv, outPtr, ()) m Q _ =>
    ((sPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (∃ (s : HxsSpecModel) (R : Mem 64 → Prop),
      sPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      (HxsWord64Slots outPtr 26 ⋆ R) m ∧
      (∀ mR, R mR → HxsSpecRoAt sPtr s mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ↔ (HxsSpecValid s ∧ (qBv.toNat : Int) < s.nQuarters)) →
        (rc = 1#64 → (HxsQuarterArcAt outPtr (hxsGenQuarterArc s qBv.toNat) ⋆ R) m') →
        (rc ≠ 1#64 → (HxsWord64Slots outPtr 26 ⋆ R) m') →
        Q (rc, ()) m')

/-- Spec 8: `brep_hxs_check_prof_pt(spec, wr, wz, wp)` — exact profile control-point validator. -/
@[expose] public def hxsCheckProfPtSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (sPtr, wrBv, wzBv, wpBv, ()) m Q _ =>
    ∃ (s : HxsSpecModel) (wr wz wp : Int),
      HxsSpecValid s ∧ HxsSpecRoAt sPtr s m ∧
      hxsInI64 wr ∧ hxsInI64 wz ∧ hxsInI64 wp ∧
      wrBv = BitVec.ofInt 64 wr ∧ wzBv = BitVec.ofInt 64 wz ∧ wpBv = BitVec.ofInt 64 wp ∧
      ∀ rc : BitVec 64, (rc = 1#64 ↔ HxsProfPtValid s wr wz wp) → Q (rc, ()) m

/-- Spec 9: `brep_hxs_wp_mul12(wp)` — exact multiplier `12 / wp`. -/
@[expose] public def hxsWpMul12Spec : Spec [i64] [i64] :=
  fun (wpBv, ()) m Q _ =>
    ∃ wp : Int,
      hxsInI64 wp ∧ wpBv = BitVec.ofInt 64 wp ∧
      Q (BitVec.ofInt 64 (hxsWpMul12 wp), ()) m

/-- Spec 10: `brep_hxs_sweep_col(spec, q, j, out_patch)` — emit one column `j ∈ {0, 1, 2}`. -/
@[expose] public def hxsSweepColSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (sPtr, qBv, jBv, pPtr, ()) m Q _ =>
    ∃ (s : HxsSpecModel) (q j : Nat) (wr wz wp : Int) (R : Mem 64 → Prop),
      qBv = BitVec.ofNat 64 q ∧ jBv = BitVec.ofNat 64 j ∧
      HxsSpecValid s ∧ (q : Int) < s.nQuarters ∧ j < 3 ∧
      HxsProfPtValid s wr wz wp ∧
      (∀ mR, R mR → HxsSpecRoAt sPtr s mR) ∧
      ((j = 0 ∧
        ((HxsColSlotsAt pPtr 0 wr wz wp ⋆ HxsWord64Slots (pPtr + 384#64) 6) ⋆ R) m ∧
        ∀ m', ((HxsColWrittenAt pPtr 0 s q wr wz wp ⋆
          HxsBox3BoundsAt (pPtr + 384#64)
            (hxsBoxAfterCol s q wr wz wp true
              { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0,
                scaleDen := 1 })) ⋆ R) m' → Q (1#64, ()) m') ∨
       (∃ b0 : HxsBox3Model,
        (j = 1 ∨ j = 2) ∧
        ((HxsColSlotsAt pPtr j wr wz wp ⋆ HxsBox3BoundsAt (pPtr + 384#64) b0) ⋆ R) m ∧
        ∀ m', ((HxsColWrittenAt pPtr j s q wr wz wp ⋆
          HxsBox3BoundsAt (pPtr + 384#64) (hxsBoxAfterCol s q wr wz wp false b0)) ⋆ R) m' →
          Q (1#64, ()) m'))

/-- Spec 11 (**[EXPORT 3]**): `brep_hxs_sweep_thread_patch(spec, q, prof, out_patch)`. -/
@[expose] public def hxsSweepThreadPatchSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (sPtr, qBv, prPtr, outPtr, ()) m Q _ =>
    ((sPtr = 0#64 ∨ prPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (∃ (s : HxsSpecModel) (pr : HxsProfileModel) (R : Mem 64 → Prop),
      sPtr ≠ 0#64 ∧ prPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      (HxsWord64Slots outPtr 60 ⋆ R) m ∧
      (∀ mR, R mR → HxsSpecRoAt sPtr s mR ∧ HxsProfileRoAt prPtr pr mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ↔ (HxsSpecValid s ∧ (qBv.toNat : Int) < s.nQuarters ∧ HxsProfileValid s pr)) →
        (rc = 1#64 → (HxsThreadPatchAt outPtr (hxsSweepThreadPatch s qBv.toNat pr) ⋆ R) m') →
        (rc ≠ 1#64 → (HxsWord64Slots outPtr 60 ⋆ R) m') →
        Q (rc, ()) m')

/-- Spec 12: `brep_hxs_twist_pt(spec, k, px, py, out_pt)` — degree-`(2, 1)` twist control pt. -/
@[expose] public def hxsTwistPtSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (tPtr, kBv, pxBv, pyBv, ptPtr, ()) m Q _ =>
    ∃ (t : HxsTwistSpecModel) (k : Nat) (px py : Int) (R : Mem 64 → Prop),
      kBv = BitVec.ofNat 64 k ∧ pxBv = BitVec.ofInt 64 px ∧ pyBv = BitVec.ofInt 64 py ∧
      HxsTwistSpecValid t ∧ k < 3 ∧ hxsInCoordBound px ∧ hxsInCoordBound py ∧
      (HxsWord64Slots ptPtr 4 ⋆ R) m ∧
      (∀ mR, R mR → HxsTwistSpecRoAt tPtr t mR) ∧
      ∀ m', (HxsCtrlPtAt ptPtr (hxsTwistPt t k px py) ⋆ R) m' → Q (1#64, ()) m'

/-- Spec 13 (**[EXPORT 4]**): `brep_hxs_twist_extrude_patch(spec, seg, out_patch)`. -/
@[expose] public def hxsTwistExtrudePatchSpec : Spec [i64, i64, i64] [i64] :=
  fun (tPtr, gPtr, outPtr, ()) m Q _ =>
    ((tPtr = 0#64 ∨ gPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (∃ (t : HxsTwistSpecModel) (g : HxsSeg2Model) (R : Mem 64 → Prop),
      tPtr ≠ 0#64 ∧ gPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      (HxsWord64Slots outPtr 34 ⋆ R) m ∧
      (∀ mR, R mR → HxsTwistSpecRoAt tPtr t mR ∧ HxsSeg2RoAt gPtr g mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ↔ (HxsTwistSpecValid t ∧ HxsSeg2Valid g)) →
        (rc = 1#64 → (HxsTwistPatchAt outPtr (hxsTwistExtrudePatch t g) ⋆ R) m') →
        (rc ≠ 1#64 → (HxsWord64Slots outPtr 34 ⋆ R) m') →
        Q (rc, ()) m')

/-- Spec 14: `brep_hxs_check_patch_aabb(p, scale0)` — patch AABB & convex-hull certifier. -/
@[expose] public def hxsCheckPatchAabbSpec : Spec [i64, i64] [i64] :=
  fun (pPtr, s0Bv, ()) m Q _ =>
    ∃ (tp : HxsThreadPatchModel) (scale0 : Int),
      HxsThreadPatchRoAt pPtr tp m ∧
      (1 : Int) ≤ scale0 ∧ scale0 ≤ 589824 ∧ s0Bv = BitVec.ofInt 64 scale0 ∧
      ∀ rc : BitVec 64, (rc = 1#64 ↔ HxsPatchAabbValid tp scale0) → Q (rc, ()) m

/-- Spec 15: `brep_hxs_check_seam(prev, cur)` — exact `C⁰` seam equality checker. -/
@[expose] public def hxsCheckSeamSpec : Spec [i64, i64] [i64] :=
  fun (prevPtr, curPtr, ()) m Q _ =>
    ∃ (pa pb : HxsThreadPatchModel),
      HxsThreadPatchRoAt prevPtr pa m ∧ HxsThreadPatchRoAt curPtr pb m ∧
      ∀ rc : BitVec 64, (rc = 1#64 ↔ HxsSeamEq pa pb) → Q (rc, ()) m

/-- Spec 16 (**[EXPORT 5]**): `brep_hxs_eval_helix_aabb_and_seams(patches, n, out_cert)`. -/
@[expose] public def hxsEvalHelixAabbAndSeamsSpec : Spec [i64, i64, i64] [i64] :=
  fun (psPtr, nBv, outPtr, ()) m Q _ =>
    ((psPtr = 0#64 ∨ outPtr = 0#64 ∨ nBv.toNat < 1 ∨ nBv.toNat > 128) ∧ Q (3#64, ()) m) ∨
    (∃ (ps : List HxsThreadPatchModel) (R : Mem 64 → Prop),
      psPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      1 ≤ ps.length ∧ ps.length ≤ 128 ∧ nBv = BitVec.ofNat 64 ps.length ∧
      (HxsWord64Slots outPtr 10 ⋆ R) m ∧
      (∀ mR, R mR → HxsPatchArrayRoAt psPtr ps mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ↔ HxsAssemblyValid ps) →
        (rc = 1#64 → (HxsAssemblyCertAt outPtr (hxsEvalAssemblyCert ps) ⋆ R) m') →
        (rc ≠ 1#64 → (HxsWord64Slots outPtr 10 ⋆ R) m') →
        Q (rc, ()) m')

/-! ## 3. Complete `16`-Entry Spec Table -/

@[expose] public def hxsSpecs : List SpecEntry :=
  [ { name := "brep_hxs_check_frame", as := [i64], rs := [i64],
      spec := hxsCheckFrameSpec }
  , { name := "brep_hxs_spec_valid", as := [i64], rs := [i64],
      spec := hxsSpecValidSpec }
  , { name := "brep_hxs_check_helix_params", as := [i64, i64], rs := [i64],
      spec := hxsCheckHelixParamsSpec }
  , { name := "brep_hxs_helix_pt", as := [i64, i64, i64, i64], rs := [i64],
      spec := hxsHelixPtSpec }
  , { name := "brep_hxs_aabb_update", as := [i64, i64, i64, i64], rs := [i64],
      spec := hxsAabbUpdateSpec }
  , { name := "brep_hxs_basis_mul12", as := [i64, i64], rs := [i64],
      spec := hxsBasisMul12Spec }
  , { name := "brep_hxs_gen_helix_quarter_arc", as := [i64, i64, i64], rs := [i64],
      spec := hxsGenHelixQuarterArcSpec }
  , { name := "brep_hxs_check_prof_pt", as := [i64, i64, i64, i64], rs := [i64],
      spec := hxsCheckProfPtSpec }
  , { name := "brep_hxs_wp_mul12", as := [i64], rs := [i64],
      spec := hxsWpMul12Spec }
  , { name := "brep_hxs_sweep_col", as := [i64, i64, i64, i64], rs := [i64],
      spec := hxsSweepColSpec }
  , { name := "brep_hxs_sweep_thread_patch", as := [i64, i64, i64, i64], rs := [i64],
      spec := hxsSweepThreadPatchSpec }
  , { name := "brep_hxs_twist_pt", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := hxsTwistPtSpec }
  , { name := "brep_hxs_twist_extrude_patch", as := [i64, i64, i64], rs := [i64],
      spec := hxsTwistExtrudePatchSpec }
  , { name := "brep_hxs_check_patch_aabb", as := [i64, i64], rs := [i64],
      spec := hxsCheckPatchAabbSpec }
  , { name := "brep_hxs_check_seam", as := [i64, i64], rs := [i64],
      spec := hxsCheckSeamSpec }
  , { name := "brep_hxs_eval_helix_aabb_and_seams", as := [i64, i64, i64], rs := [i64],
      spec := hxsEvalHelixAabbAndSeamsSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
