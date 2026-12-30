/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.VKernelCurvedEval

/-!
# 100% Tier-1 Full Functional `Spec.XFree` Contracts for Track C `NativeBRepVKernelCurvedEval`
  (`BRep/Spec/VKernelCurvedEval.lean`)

Exit-insensitive (`Spec.XFree`), **100% Tier-1 full functional** separation-logic contracts for
ALL `17` pure-GPR dual-arch (`Amd64` + `Arm64`) functions (`6` exported + `11` internal helpers,
every function `<= 5` GPR args) in `BRep/Src/VKernelCurvedEval.lean` (**ZERO** Tier-2 shortcuts,
**ZERO** unconstrained `∃ R'` frame drops, exact total-correctness postconditions matching
`Ref/VKernelCurvedEval.lean` word-for-word).

Strictly `[P-Spec]`-clean (`0` theorems/proofs, `0` `Proof.*` or cross-`Spec` imports, `0` blanket
`public section`, `100%` `@[expose]`, strict `vkce*` / `Vkce*` public prefix for `[M7]`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Reusable Word-Slot & Struct/Array Layout Predicates (`Vkce*`) -/

/-- Writable uninitialized `n`-word `u64` array slot at `base`. -/
@[expose] public def VkceWord64Slots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => (fun m => ∃ w : BitVec 64, cell64 base w m) ⋆
              VkceWord64Slots (base + 8#64) n

/-- Writable contiguous `u64` array at `base`. -/
@[expose] public def VkceWord64ArrayAt (base : BitVec 64) : List Nat → Mem 64 → Prop
  | [] => emp
  | x :: rest => (fun m => x < 2 ^ 64 ∧ cell64 base (BitVec.ofNat 64 x) m) ⋆
                  VkceWord64ArrayAt (base + 8#64) rest

/-- Owned 16-byte `BrepVkabI128` at `p`. -/
@[expose] public def VkceI128At (p : BitVec 64) (v : VkabI128Model) (m : Mem 64) : Prop :=
  v.lo < 2 ^ 64 ∧ vkceInI64 v.hi ∧
  (cell64 p (BitVec.ofNat 64 v.lo) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 v.hi)) m

/-- Read-only 16-byte `BrepVkabI128` at `p`. -/
@[expose] public def VkceI128RoAt (p : BitVec 64) (v : VkabI128Model) (m : Mem 64) : Prop :=
  v.lo < 2 ^ 64 ∧ vkceInI64 v.hi ∧
  loadVal m i64 p = some (BitVec.ofNat 64 v.lo) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 v.hi)

/-- Owned 16-byte `BrepVkceUvPt` at `p`. -/
@[expose] public def VkceUvPtAt (p : BitVec 64) (pt : VkceUvPtModel) (m : Mem 64) : Prop :=
  vkceInI64 pt.u ∧ vkceInI64 pt.v ∧
  (cell64 p (BitVec.ofInt 64 pt.u) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 pt.v)) m

/-- Read-only 16-byte `BrepVkceUvPt` at `p`. -/
@[expose] public def VkceUvPtRoAt (p : BitVec 64) (pt : VkceUvPtModel) (m : Mem 64) : Prop :=
  vkceInI64 pt.u ∧ vkceInI64 pt.v ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pt.u) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pt.v)

/-- Writable `BrepVkceUvPt` array at `base`. -/
@[expose] public def VkceUvPtArrayAt (base : BitVec 64) : List VkceUvPtModel → Mem 64 → Prop
  | [] => emp
  | pt :: rest => VkceUvPtAt base pt ⋆ VkceUvPtArrayAt (base + 16#64) rest

/-- Writable uninitialized `n`-element `BrepVkceUvPt` buffer at `base`. -/
@[expose] public def VkceUvPtSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkceWord64Slots base 2 ⋆ VkceUvPtSlots (base + 16#64) n

/-- Read-only `BrepVkceUvPt` array at `base`. -/
@[expose] public def VkceUvPtRoArrayAt (base : BitVec 64) (pts : List VkceUvPtModel)
    (m : Mem 64) : Prop :=
  ∀ k, (hk : k < pts.length) →
    VkceUvPtRoAt (base + BitVec.ofNat 64 (16 * k)) pts[k] m

/-- Read-only 48-byte `BrepVkceUvSeg` at `p`. -/
@[expose] public def VkceUvSegRoAt (p : BitVec 64) (s : VkceUvSegModel) (m : Mem 64) : Prop :=
  vkceInI64 s.u0 ∧ vkceInI64 s.v0 ∧ vkceInI64 s.u1 ∧ vkceInI64 s.v1 ∧
  s.curveTag < 2 ^ 64 ∧ s.flags < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 s.u0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 s.v0) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.u1) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.v1) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 s.curveTag) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 s.flags)

/-- Read-only `BrepVkceUvSeg` array at `base`. -/
@[expose] public def VkceUvSegRoArrayAt (base : BitVec 64) (segs : List VkceUvSegModel)
    (m : Mem 64) : Prop :=
  ∀ k, (hk : k < segs.length) →
    VkceUvSegRoAt (base + BitVec.ofNat 64 (48 * k)) segs[k] m

/-- Read-only 32-byte `BrepVkceUvArrDesc` at `p`. -/
@[expose] public def VkceUvArrDescRoAt (p : BitVec 64) (d : VkceUvArrDescModel)
    (m : Mem 64) : Prop :=
  d.nSegs < 2 ^ 64 ∧ vkceInI64 d.uPeriod ∧ d.heCap < 2 ^ 64 ∧ d.loopCap < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 d.nSegs) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 d.uPeriod) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 d.heCap) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 d.loopCap)

/-- Owned 64-byte `BrepVkceUvHe` at `p`. -/
@[expose] public def VkceUvHeAt (p : BitVec 64) (h : VkceUvHeModel) (m : Mem 64) : Prop :=
  h.v0 < 2 ^ 64 ∧ h.v1 < 2 ^ 64 ∧ h.twin < 2 ^ 64 ∧ h.next < 2 ^ 64 ∧
  h.prev < 2 ^ 64 ∧ h.faceLoop < 2 ^ 64 ∧ h.segId < 2 ^ 64 ∧ h.dirSense < 2 ^ 64 ∧
  (cell64 p (BitVec.ofNat 64 h.v0) ⋆
   cell64 (p + 8#64) (BitVec.ofNat 64 h.v1) ⋆
   cell64 (p + 16#64) (BitVec.ofNat 64 h.twin) ⋆
   cell64 (p + 24#64) (BitVec.ofNat 64 h.next) ⋆
   cell64 (p + 32#64) (BitVec.ofNat 64 h.prev) ⋆
   cell64 (p + 40#64) (BitVec.ofNat 64 h.faceLoop) ⋆
   cell64 (p + 48#64) (BitVec.ofNat 64 h.segId) ⋆
   cell64 (p + 56#64) (BitVec.ofNat 64 h.dirSense)) m

/-- Writable `BrepVkceUvHe` array at `base`. -/
@[expose] public def VkceUvHeArrayAt (base : BitVec 64) : List VkceUvHeModel → Mem 64 → Prop
  | [] => emp
  | h :: rest => VkceUvHeAt base h ⋆ VkceUvHeArrayAt (base + 64#64) rest

/-- Writable uninitialized `n`-element `BrepVkceUvHe` buffer at `base`. -/
@[expose] public def VkceUvHeSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkceWord64Slots base 8 ⋆ VkceUvHeSlots (base + 64#64) n

/-- Owned 48-byte `BrepVkceUvLoop` at `p`. -/
@[expose] public def VkceUvLoopAt (p : BitVec 64) (lp : VkceUvLoopModel) (m : Mem 64) : Prop :=
  lp.firstHe < 2 ^ 64 ∧ lp.nEdges < 2 ^ 64 ∧ vkceInI64 lp.areaSgn ∧ lp.pad < 2 ^ 64 ∧
  (cell64 p (BitVec.ofNat 64 lp.firstHe) ⋆
   cell64 (p + 8#64) (BitVec.ofNat 64 lp.nEdges) ⋆
   VkceI128At (p + 16#64) lp.area2 ⋆
   cell64 (p + 32#64) (BitVec.ofInt 64 lp.areaSgn) ⋆
   cell64 (p + 40#64) (BitVec.ofNat 64 lp.pad)) m

/-- Writable `BrepVkceUvLoop` array at `base`. -/
@[expose] public def VkceUvLoopArrayAt (base : BitVec 64) : List VkceUvLoopModel → Mem 64 → Prop
  | [] => emp
  | lp :: rest => VkceUvLoopAt base lp ⋆ VkceUvLoopArrayAt (base + 48#64) rest

/-- Writable uninitialized `n`-element `BrepVkceUvLoop` buffer at `base`. -/
@[expose] public def VkceUvLoopSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkceWord64Slots base 6 ⋆ VkceUvLoopSlots (base + 48#64) n

/-- Owned 64-byte `BrepVkceUvArrScratch` header at `p`. -/
@[expose] public def VkceUvArrScratchHdrAt (p : BitVec 64)
    (vPtr : BitVec 64) (vCap : Nat) (oPtr visPtr : BitVec 64)
    (nVerts nHes nLoops pad : Nat) (m : Mem 64) : Prop :=
  vCap < 2 ^ 64 ∧ nVerts < 2 ^ 64 ∧ nHes < 2 ^ 64 ∧ nLoops < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
  (cell64 p vPtr ⋆
   cell64 (p + 8#64) (BitVec.ofNat 64 vCap) ⋆
   cell64 (p + 16#64) oPtr ⋆
   cell64 (p + 24#64) visPtr ⋆
   cell64 (p + 32#64) (BitVec.ofNat 64 nVerts) ⋆
   cell64 (p + 40#64) (BitVec.ofNat 64 nHes) ⋆
   cell64 (p + 48#64) (BitVec.ofNat 64 nLoops) ⋆
   cell64 (p + 56#64) (BitVec.ofNat 64 pad)) m

/-- Read-only 16-byte `BrepVkceUvRingSpan` at `p`. -/
@[expose] public def VkceUvRingSpanRoAt (p : BitVec 64) (r : VkceUvRingSpanModel)
    (m : Mem 64) : Prop :=
  r.start < 2 ^ 64 ∧ r.count < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 r.start) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 r.count)

/-- Read-only `BrepVkceUvRingSpan` array at `base`. -/
@[expose] public def VkceUvRingSpanRoArrayAt (base : BitVec 64)
    (rings : List VkceUvRingSpanModel) (m : Mem 64) : Prop :=
  ∀ k, (hk : k < rings.length) →
    VkceUvRingSpanRoAt (base + BitVec.ofNat 64 (16 * k)) rings[k] m

/-- Field-range invariant for 128-byte `BrepVkabSurf`. -/
@[expose] public def VkceSurfInRange (s : VkabSurfModel) : Prop :=
  s.surfId < 2 ^ 32 ∧ s.kind < 2 ^ 32 ∧ s.frameScale < 2 ^ 64 ∧
  vkceInI64 s.cx ∧ vkceInI64 s.cy ∧ vkceInI64 s.cz ∧
  vkceInI64 s.ux ∧ vkceInI64 s.uy ∧ vkceInI64 s.uz ∧
  vkceInI64 s.vx ∧ vkceInI64 s.vy ∧ vkceInI64 s.vz ∧
  vkceInI64 s.wx ∧ vkceInI64 s.wy ∧ vkceInI64 s.wz ∧
  vkceInI64 s.r1 ∧ vkceInI64 s.r2

/-- Read-only 128-byte `BrepVkabSurf` at `p`. -/
@[expose] public def VkceSurfRoAt (p : BitVec 64) (s : VkabSurfModel) (m : Mem 64) : Prop :=
  VkceSurfInRange s ∧
  loadVal m i32 p = some (BitVec.ofNat 32 s.surfId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 s.kind) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 s.frameScale) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.cx) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.cy) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.cz) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.ux) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 s.uy) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 s.uz) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 s.vx) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 s.vy) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 s.vz) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 s.wx) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 s.wy) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 s.wz) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 s.r1) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 s.r2)

/-- Read-only 64-byte `BrepVkceSsiSample` at `p`. -/
@[expose] public def VkceSsiSampleRoAt (p : BitVec 64) (pt : VkceSsiSampleModel)
    (m : Mem 64) : Prop :=
  vkceInI64 pt.xQ ∧ vkceInI64 pt.yQ ∧ vkceInI64 pt.zQ ∧ pt.q < 2 ^ 64 ∧
  vkceInI64 pt.u ∧ vkceInI64 pt.v ∧ vkceInI64 pt.t ∧ pt.pad < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pt.xQ) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pt.yQ) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 pt.zQ) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 pt.q) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 pt.u) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 pt.v) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 pt.t) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 pt.pad)

/-- Read-only `BrepVkceSsiSample` array at `base`. -/
@[expose] public def VkceSsiSampleRoArrayAt (base : BitVec 64)
    (pts : List VkceSsiSampleModel) (m : Mem 64) : Prop :=
  ∀ k, (hk : k < pts.length) →
    VkceSsiSampleRoAt (base + BitVec.ofNat 64 (64 * k)) pts[k] m

/-- Read-only 80-byte `BrepVkceSsiCertCfg` at `p`. -/
@[expose] public def VkceSsiCertCfgRoAt (p : BitVec 64) (c : VkceSsiCertCfgModel)
    (epPtr bzPtr : BitVec 64) (m : Mem 64) : Prop :=
  c.nPts < 2 ^ 64 ∧ c.tolANum < 2 ^ 64 ∧ c.tolADen < 2 ^ 64 ∧
  c.tolBNum < 2 ^ 64 ∧ c.tolBDen < 2 ^ 64 ∧ c.maxStepSq < 2 ^ 64 ∧
  c.hasEndpoints < 2 ^ 64 ∧ c.hasBezier < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 c.nPts) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 c.tolANum) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 c.tolADen) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 c.tolBNum) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 c.tolBDen) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 c.maxStepSq) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 c.hasEndpoints) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 c.hasBezier) ∧
  loadVal m i64 (p + 64#64) = some epPtr ∧
  loadVal m i64 (p + 72#64) = some bzPtr

/-- Owned 64-byte `BrepVkceSsiCertOut` at `p`. -/
@[expose] public def VkceSsiCertOutAt (p : BitVec 64) (o : VkceSsiCertOutModel)
    (m : Mem 64) : Prop :=
  vkceInI64 o.minX ∧ vkceInI64 o.minY ∧ vkceInI64 o.minZ ∧
  vkceInI64 o.maxX ∧ vkceInI64 o.maxY ∧ vkceInI64 o.maxZ ∧
  o.nChecked < 2 ^ 64 ∧ o.bezEnclosed < 2 ^ 64 ∧
  (cell64 p (BitVec.ofInt 64 o.minX) ⋆
   cell64 (p + 8#64) (BitVec.ofInt 64 o.minY) ⋆
   cell64 (p + 16#64) (BitVec.ofInt 64 o.minZ) ⋆
   cell64 (p + 24#64) (BitVec.ofInt 64 o.maxX) ⋆
   cell64 (p + 32#64) (BitVec.ofInt 64 o.maxY) ⋆
   cell64 (p + 40#64) (BitVec.ofInt 64 o.maxZ) ⋆
   cell64 (p + 48#64) (BitVec.ofNat 64 o.nChecked) ⋆
   cell64 (p + 56#64) (BitVec.ofNat 64 o.bezEnclosed)) m

/-- Read-only 80-byte `BrepVkceTri3` at `p`. -/
@[expose] public def VkceTri3RoAt (p : BitVec 64) (t : VkceTri3Model) (m : Mem 64) : Prop :=
  vkceInI64 t.x0 ∧ vkceInI64 t.y0 ∧ vkceInI64 t.z0 ∧
  vkceInI64 t.x1 ∧ vkceInI64 t.y1 ∧ vkceInI64 t.z1 ∧
  vkceInI64 t.x2 ∧ vkceInI64 t.y2 ∧ vkceInI64 t.z2 ∧ t.epsChord < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 t.x0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 t.y0) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 t.z0) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 t.x1) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 t.y1) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 t.z1) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 t.x2) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 t.y2) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 t.z2) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofNat 64 t.epsChord)

/-- Read-only `BrepVkceTri3` array at `base`. -/
@[expose] public def VkceTri3RoArrayAt (base : BitVec 64) (tris : List VkceTri3Model)
    (m : Mem 64) : Prop :=
  ∀ k, (hk : k < tris.length) →
    VkceTri3RoAt (base + BitVec.ofNat 64 (80 * k)) tris[k] m

/-- Owned 128-byte `BrepVkceVolAreaAcc` at `p`. -/
@[expose] public def VkceVolAreaAccAt (p : BitVec 64) (a : VkceVolAreaAccModel)
    (m : Mem 64) : Prop :=
  a.nTris < 2 ^ 64 ∧ a.pad < 2 ^ 64 ∧
  (VkceI128At p a.vol6 ⋆
   VkceI128At (p + 16#64) a.vol6Lo ⋆
   VkceI128At (p + 32#64) a.vol6Hi ⋆
   VkceI128At (p + 48#64) a.area2Sq ⋆
   VkceI128At (p + 64#64) a.area2Lo ⋆
   VkceI128At (p + 80#64) a.area2Hi ⋆
   VkceI128At (p + 96#64) a.vol6Err ⋆
   cell64 (p + 112#64) (BitVec.ofNat 64 a.nTris) ⋆
   cell64 (p + 120#64) (BitVec.ofNat 64 a.pad)) m

/-- Read-only 128-byte `BrepVkceShellDesc` at `p`. -/
@[expose] public def VkceShellDescRoAt (p : BitVec 64) (sh : VkceShellDescModel)
    (m : Mem 64) : Prop :=
  vkceInI64 sh.minX ∧ vkceInI64 sh.minY ∧ vkceInI64 sh.minZ ∧
  vkceInI64 sh.maxX ∧ vkceInI64 sh.maxY ∧ vkceInI64 sh.maxZ ∧
  sh.isCavity < 2 ^ 64 ∧ sh.pad < 2 ^ 64 ∧
  VkceI128RoAt p sh.vol6 m ∧
  VkceI128RoAt (p + 16#64) sh.vol6Err m ∧
  VkceI128RoAt (p + 32#64) sh.area2Lo m ∧
  VkceI128RoAt (p + 48#64) sh.area2Hi m ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 sh.minX) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 sh.minY) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 sh.minZ) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 sh.maxX) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 sh.maxY) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 sh.maxZ) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofNat 64 sh.isCavity) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofNat 64 sh.pad)

/-- Read-only `BrepVkceShellDesc` array at `base`. -/
@[expose] public def VkceShellDescRoArrayAt (base : BitVec 64)
    (shells : List VkceShellDescModel) (m : Mem 64) : Prop :=
  ∀ k, (hk : k < shells.length) →
    VkceShellDescRoAt (base + BitVec.ofNat 64 (128 * k)) shells[k] m

/-- Owned 144-byte `BrepVkceMergedSolid` at `p`. -/
@[expose] public def VkceMergedSolidAt (p : BitVec 64) (s : VkceMergedSolidModel)
    (m : Mem 64) : Prop :=
  vkceInI64 s.minX ∧ vkceInI64 s.minY ∧ vkceInI64 s.minZ ∧
  vkceInI64 s.maxX ∧ vkceInI64 s.maxY ∧ vkceInI64 s.maxZ ∧
  s.nOuter < 2 ^ 64 ∧ s.nCavity < 2 ^ 64 ∧
  (VkceI128At p s.totalVol6 ⋆
   VkceI128At (p + 16#64) s.totalVol6Lo ⋆
   VkceI128At (p + 32#64) s.totalVol6Hi ⋆
   VkceI128At (p + 48#64) s.totalArea2Lo ⋆
   VkceI128At (p + 64#64) s.totalArea2Hi ⋆
   cell64 (p + 80#64) (BitVec.ofInt 64 s.minX) ⋆
   cell64 (p + 88#64) (BitVec.ofInt 64 s.minY) ⋆
   cell64 (p + 96#64) (BitVec.ofInt 64 s.minZ) ⋆
   cell64 (p + 104#64) (BitVec.ofInt 64 s.maxX) ⋆
   cell64 (p + 112#64) (BitVec.ofInt 64 s.maxY) ⋆
   cell64 (p + 120#64) (BitVec.ofInt 64 s.maxZ) ⋆
   cell64 (p + 128#64) (BitVec.ofNat 64 s.nOuter) ⋆
   cell64 (p + 136#64) (BitVec.ofNat 64 s.nCavity)) m

/-! ## 2. Exact 100% Tier-1 `Spec.XFree` Contracts (Fns 1..17) -/

/-- Fn 1: `brep_vkce_umul64_hi(ua, ub) -> floor((ua * ub) / 2^64)`. -/
@[expose] public def vkceUmul64HiSpec : Spec [i64, i64] [i64] :=
  fun (ua, ub, ()) m Q _ =>
    Q (BitVec.ofNat 64 (vkceUmul64Hi ua.toNat ub.toNat), ()) m

/-- Fn 2: `brep_vkce_mul128_hi(a, b) -> floor((a * b) / 2^64)`. -/
@[expose] public def vkceMul128HiSpec : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ =>
    Q (BitVec.ofInt 64 (vkceMul128Hi a.toInt b.toInt), ()) m

/-- Fn 3: `brep_vkce_cmp_mul128(a, b, c, d) -> sign(a * b - c * d)`. -/
@[expose] public def vkceCmpMul128Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (a, b, c, d, ()) m Q _ =>
    Q (BitVec.ofInt 64 (vkceCmpMul128 a.toInt b.toInt c.toInt d.toInt), ()) m

/-- Fn 4: `brep_vkce_add_i128(acc, lo, hi) -> 1` (exact 128-bit in-place addition). -/
@[expose] public def vkceAddI128Spec : Spec [i64, i64, i64] [i64] :=
  fun (pAcc, lo, hi, ()) m Q _ =>
    ∃ (cur : VkabI128Model) (R : Mem 64 → Prop),
      vkceInI128 (vkabI128Val cur + (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int))) ∧
      (VkceI128At pAcc cur ⋆ R) m ∧
      ∀ m', (VkceI128At pAcc
              (vkabI128OfInt (vkabI128Val cur + (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int))))
              ⋆ R) m' →
        Q (BitVec.ofNat 64 vkceOk, ()) m'

/-- Fn 5: `brep_vkce_sub_i128(acc, lo, hi) -> 1` (exact 128-bit in-place subtraction). -/
@[expose] public def vkceSubI128Spec : Spec [i64, i64, i64] [i64] :=
  fun (pAcc, lo, hi, ()) m Q _ =>
    ∃ (cur : VkabI128Model) (R : Mem 64 → Prop),
      vkceInI128 (vkabI128Val cur - (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int))) ∧
      (VkceI128At pAcc cur ⋆ R) m ∧
      ∀ m', (VkceI128At pAcc
              (vkabI128OfInt (vkabI128Val cur - (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int))))
              ⋆ R) m' →
        Q (BitVec.ofNat 64 vkceOk, ()) m'

/-- Fn 6: `brep_vkce_isqrt64(n) -> floor(sqrt(n))`. -/
@[expose] public def vkceIsqrt64Spec : Spec [i64] [i64] :=
  fun (n, ()) m Q _ =>
    Q (BitVec.ofNat 64 (vkceIsqrt64 n.toNat), ()) m

/-- Fn 7: `brep_vkce_floor_div(num, den) -> floor(num / den)`. -/
@[expose] public def vkceFloorDivSpec : Spec [i64, i64] [i64] :=
  fun (num, den, ()) m Q _ =>
    1 ≤ den.toNat ∧ den.toNat ≤ vkceCurveMaxQ ∧
    -(2 ^ 60 : Int) ≤ num.toInt ∧ num.toInt ≤ (2 ^ 60 : Int) ∧
    Q (BitVec.ofInt 64 (vkceFloorDiv num.toInt den.toNat), ()) m

/-- Fn 8: `brep_vkce_cmp_angle(du1, dv1, du2, dv2) -> CCW angle order in {-1, 0, +1}`. -/
@[expose] public def vkceCmpAngleSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (du1, dv1, du2, dv2, ()) m Q _ =>
    Q (BitVec.ofInt 64 (vkceCmpAngle du1.toInt dv1.toInt du2.toInt dv2.toInt), ()) m

/-- Fn 9: `brep_vkce_segs_noncrossing(a, b, u_period) -> 1/0`. -/
@[expose] public def vkceSegsNoncrossingSpec : Spec [i64, i64, i64] [i64] :=
  fun (pA, pB, uPer, ()) m Q _ =>
    ∃ (sa sb : VkceUvSegModel),
      VkceUvSegRoAt pA sa m ∧ VkceUvSegRoAt pB sb m ∧
      0 ≤ uPer.toInt ∧ uPer.toInt ≤ vkceUvBound ∧
      vkceInUv sa.u0 ∧ vkceInUv sa.v0 ∧ vkceInUv sa.u1 ∧ vkceInUv sa.v1 ∧
      vkceInUv sb.u0 ∧ vkceInUv sb.v0 ∧ vkceInUv sb.u1 ∧ vkceInUv sb.v1 ∧
      Q (BitVec.ofNat 64 (if vkceSegsNoncrossingB sa sb uPer.toInt then 1 else 0), ()) m

/-- Fn 10: `brep_vkce_arrange_link_verts(segs, out_hes, n_hes, scr) -> 1 | 7`. -/
@[expose] public def vkceArrangeLinkVertsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pSegs, pHes, nHes, pScr, ()) m Q _ =>
    ∃ (segs : List VkceUvSegModel) (hes0 : List VkceUvHeModel)
      (vPtr oPtr visPtr : BitVec 64) (vCap nVerts nLoops pad : Nat)
      (R : Mem 64 → Prop) (mR : Mem 64),
      R mR ∧
      hes0.length = nHes.toNat ∧ 1 ≤ segs.length ∧ segs.length ≤ vkceMaxSegs ∧
      nHes.toNat = 2 * segs.length ∧ nVerts ≤ nHes.toNat ∧
      (∀ s ∈ segs, vkceInUv s.u0 ∧ vkceInUv s.v0 ∧ vkceInUv s.u1 ∧ vkceInUv s.v1) ∧
      (∀ h ∈ hes0, h.v0 < nVerts ∧ h.v1 < nVerts ∧ h.twin < hes0.length ∧
        h.segId < segs.length ∧ h.dirSense ≤ 1) ∧
      (∀ h, (hh : h < hes0.length) →
        hes0[hes0[h].twin]?.map VkceUvHeModel.twin = some h ∧ hes0[h].twin ≠ h) ∧
      VkceUvSegRoArrayAt pSegs segs mR ∧
      (VkceUvHeArrayAt pHes hes0 ⋆
       VkceWord64Slots oPtr nHes.toNat ⋆
       VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes.toNat nLoops pad ⋆
       Eq mR) m ∧
      match vkceLinkAllVerts segs hes0 nVerts with
      | some hes1 =>
        ∀ m',
          (VkceUvHeArrayAt pHes hes1 ⋆
           VkceWord64Slots oPtr nHes.toNat ⋆
           VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes.toNat nLoops pad ⋆
           R) m' →
          Q (BitVec.ofNat 64 vkceOk, ()) m'
      | none =>
        ∀ m',
          (VkceUvHeSlots pHes nHes.toNat ⋆
           VkceWord64Slots oPtr nHes.toNat ⋆
           VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes.toNat nLoops pad ⋆
           R) m' →
          Q (BitVec.ofNat 64 vkceErrIntersect, ()) m'

/-- Fn 11 [EXPORT]: `brep_vkce_arrange_uv_2d(desc, segs, out_hes, out_loops, scr) -> rc`. -/
@[expose] public def vkceArrangeUv2dSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pDesc, pSegs, pHes, pLoops, pScr, ()) m Q _ =>
    if pDesc = 0#64 ∨ pSegs = 0#64 ∨ pHes = 0#64 ∨ pLoops = 0#64 ∨ pScr = 0#64 then
      Q (BitVec.ofNat 64 vkceErrDegenerate, ()) m
    else
      ∃ (desc : VkceUvArrDescModel) (segs : List VkceUvSegModel)
        (vPtr oPtr visPtr : BitVec 64) (vCap nV0 nH0 nL0 pad0 : Nat)
        (R : Mem 64 → Prop) (mR : Mem 64),
        R mR ∧
        VkceUvArrDescRoAt pDesc desc mR ∧
        (if vPtr = 0#64 ∨ oPtr = 0#64 ∨ visPtr = 0#64 then
           (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV0 nH0 nL0 pad0 ⋆ Eq mR) m ∧
           Q (BitVec.ofNat 64 vkceErrDegenerate, ()) m
         else if desc.nSegs = 0 ∨ vkceMaxSegs < desc.nSegs ∨
                 desc.uPeriod < 0 ∨ vkceUvBound < desc.uPeriod then
           (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV0 nH0 nL0 pad0 ⋆ Eq mR) m ∧
           Q (BitVec.ofNat 64 vkceErrDegenerate, ()) m
         else if desc.heCap < 2 * desc.nSegs ∨ desc.loopCap = 0 then
           (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV0 nH0 nL0 pad0 ⋆ Eq mR) m ∧
           Q (BitVec.ofNat 64 vkceErrCapacity, ()) m
         else
           segs.length = desc.nSegs ∧
           VkceUvSegRoArrayAt pSegs segs mR ∧
           (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV0 nH0 nL0 pad0 ⋆
            VkceUvPtSlots vPtr vCap ⋆
            VkceWord64Slots oPtr desc.heCap ⋆
            VkceWord64Slots visPtr desc.heCap ⋆
            VkceUvHeSlots pHes desc.heCap ⋆
            VkceUvLoopSlots pLoops desc.loopCap ⋆
            Eq mR) m ∧
           let (rc, verts, hes, loops) := vkceArrangeUv2dEval desc segs vCap
           if rc = vkceOk then
             ∀ m',
               (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr
                  verts.length hes.length loops.length pad0 ⋆
                VkceUvPtArrayAt vPtr verts ⋆
                VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length))
                  (vCap - verts.length) ⋆
                VkceWord64Slots oPtr desc.heCap ⋆
                VkceWord64Slots visPtr desc.heCap ⋆
                VkceUvHeArrayAt pHes hes ⋆
                VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * hes.length))
                  (desc.heCap - hes.length) ⋆
                VkceUvLoopArrayAt pLoops loops ⋆
                VkceUvLoopSlots (pLoops + BitVec.ofNat 64 (48 * loops.length))
                  (desc.loopCap - loops.length) ⋆
                R) m' →
               Q (BitVec.ofNat 64 vkceOk, ()) m'
           else
             ∀ m' nV' nH' nL',
               (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV' nH' nL' pad0 ⋆
                VkceUvPtSlots vPtr vCap ⋆
                VkceWord64Slots oPtr desc.heCap ⋆
                VkceWord64Slots visPtr desc.heCap ⋆
                VkceUvHeSlots pHes desc.heCap ⋆
                VkceUvLoopSlots pLoops desc.loopCap ⋆
                R) m' →
               Q (BitVec.ofNat 64 rc, ()) m')

/-- Fn 12 [EXPORT]: `brep_vkce_uv_point_winding(pts, rings, n_rings, query, out_winding) -> cls`. -/
@[expose] public def vkceUvPointWindingSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pPts, pRings, nRings, pQuery, pOutW, ()) m Q _ =>
    if pPts = 0#64 ∨ pRings = 0#64 ∨ pQuery = 0#64 ∨ pOutW = 0#64 then
      Q (BitVec.ofNat 64 vkceWindErr, ()) m
    else if nRings.toNat = 0 ∨ vkceMaxRings < nRings.toNat then
      Q (BitVec.ofNat 64 vkceWindErr, ()) m
    else
      ∃ (pts : List VkceUvPtModel) (rings : List VkceUvRingSpanModel)
        (query : VkceUvPtModel) (w0 : BitVec 64) (R : Mem 64 → Prop) (mR : Mem 64),
        R mR ∧
        rings.length = nRings.toNat ∧
        VkceUvPtRoAt pQuery query mR ∧
        VkceUvRingSpanRoArrayAt pRings rings mR ∧
        (∀ r ∈ rings, 3 ≤ r.count ∧ r.start + r.count ≤ vkceMaxPolyPts →
          r.start + r.count ≤ pts.length) ∧
        VkceUvPtRoArrayAt pPts pts mR ∧
        (cell64 pOutW w0 ⋆ Eq mR) m ∧
        ((VkceUvWindInputValid pts rings query ∧
          let (rc, w) := vkceUvPointWindingRes pts rings query
          ∀ m', (cell64 pOutW (BitVec.ofInt 64 w) ⋆ R) m' →
            Q (BitVec.ofNat 64 rc, ()) m') ∨
         (¬ VkceUvWindInputValid pts rings query ∧
          Q (BitVec.ofNat 64 vkceWindErr, ()) m))

/-- Fn 13 [EXPORT]: `brep_vkce_check_surf(s) -> 1 | 3`. -/
@[expose] public def vkceCheckSurfSpec : Spec [i64] [i64] :=
  fun (pSurf, ()) m Q _ =>
    if pSurf = 0#64 then
      Q (BitVec.ofNat 64 vkceErrDegenerate, ()) m
    else
      ∃ s : VkabSurfModel,
        VkceSurfRoAt pSurf s m ∧
        ∀ rc : BitVec 64,
          (rc = BitVec.ofNat 64 vkceOk ∨ rc = BitVec.ofNat 64 vkceErrDegenerate) →
          (rc = BitVec.ofNat 64 vkceOk ↔ VkabSurfValid s) →
          Q (rc, ()) m

/-- Fn 14: `brep_vkce_surf_tol_ok_q(s, pt, tol_num, tol_den) -> 1 | 0`. -/
@[expose] public def vkceSurfTolOkQSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pSurf, pPt, tolNum, tolDen, ()) m Q _ =>
    ∃ (s : VkabSurfModel) (pt : VkceSsiSampleModel),
      VkceSurfRoAt pSurf s m ∧ VkceSsiSampleRoAt pPt pt m ∧
      VkabSurfValid s ∧
      tolNum.toNat ≤ vkceMaxTol ∧ 1 ≤ tolDen.toNat ∧ tolDen.toNat ≤ vkceMaxTol ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = 0#64) →
        (rc = 1#64 ↔ VkcbSurfTolOkQ s (vkceSampleToVkcb pt) tolNum.toNat tolDen.toNat) →
        Q (rc, ()) m

/-- Fn 15 [EXPORT]: `brep_vkce_certify_ssi_monotone_chain(sa, sb, pts, cfg, out) -> 1 | 6`. -/
@[expose] public def vkceCertifySsiMonotoneChainSpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pSa, pSb, pPts, pCfg, pOut, ()) m Q _ =>
    if pSa = 0#64 ∨ pSb = 0#64 ∨ pPts = 0#64 ∨ pCfg = 0#64 ∨ pOut = 0#64 then
      Q (BitVec.ofNat 64 vkceErrCertFail, ()) m
    else
      ∃ (sa sb : VkabSurfModel) (pts eps bz : List VkceSsiSampleModel)
        (cfg : VkceSsiCertCfgModel) (epPtr bzPtr : BitVec 64)
        (R : Mem 64 → Prop) (mR : Mem 64),
        R mR ∧
        VkceSurfRoAt pSa sa mR ∧ VkceSurfRoAt pSb sb mR ∧
        VkceSsiCertCfgRoAt pCfg cfg epPtr bzPtr mR ∧
        (2 ≤ cfg.nPts ∧ cfg.nPts ≤ vkceMaxSamples →
          pts.length = cfg.nPts ∧ VkceSsiSampleRoArrayAt pPts pts mR) ∧
        (cfg.hasEndpoints = 1 ∧ epPtr ≠ 0#64 →
          2 ≤ eps.length ∧ VkceSsiSampleRoArrayAt epPtr eps mR) ∧
        (cfg.hasBezier = 1 ∧ bzPtr ≠ 0#64 →
          4 ≤ bz.length ∧ VkceSsiSampleRoArrayAt bzPtr bz mR) ∧
        (VkceWord64Slots pOut 8 ⋆ Eq mR) m ∧
        (((cfg.hasEndpoints = 1 → epPtr ≠ 0#64) ∧ (cfg.hasBezier = 1 → bzPtr ≠ 0#64) ∧
          VkceSsiChainCertOk sa sb pts cfg eps bz ∧
          ∀ m', (VkceSsiCertOutAt pOut (vkceSsiChainCertOut pts cfg bz) ⋆ R) m' →
            Q (BitVec.ofNat 64 vkceOk, ()) m') ∨
         (¬ ((cfg.hasEndpoints = 1 → epPtr ≠ 0#64) ∧ (cfg.hasBezier = 1 → bzPtr ≠ 0#64) ∧
             VkceSsiChainCertOk sa sb pts cfg eps bz) ∧
          Q (BitVec.ofNat 64 vkceErrCertFail, ()) m))

/-- Fn 16 [EXPORT]: `brep_vkce_accumulate_poly_vol_area(tris, n_tris, reset_acc, acc) -> rc`. -/
@[expose] public def vkceAccumulatePolyVolAreaSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pTris, nTris, resetAcc, pAcc, ()) m Q _ =>
    if pTris = 0#64 ∨ pAcc = 0#64 then
      Q (BitVec.ofNat 64 vkceErrDegenerate, ()) m
    else if nTris.toNat = 0 ∨ vkceMaxTris < nTris.toNat ∨ 1 < resetAcc.toNat then
      Q (BitVec.ofNat 64 vkceErrDegenerate, ()) m
    else
      ∃ (tris : List VkceTri3Model) (acc0 : VkceVolAreaAccModel)
        (R : Mem 64 → Prop) (mR : Mem 64),
        R mR ∧
        tris.length = nTris.toNat ∧
        VkceTri3RoArrayAt pTris tris mR ∧
        (VkceVolAreaAccAt pAcc acc0 ⋆ Eq mR) m ∧
        if resetAcc.toNat = 0 ∧
           (vkceMaxTris < acc0.nTris ∨ vkceMaxTris < acc0.nTris + tris.length) then
          Q (BitVec.ofNat 64 vkceErrCapacity, ()) m
        else
          (((resetAcc.toNat = 0 → VkceAccInRange acc0) ∧ (∀ t ∈ tris, VkceTri3Valid t) ∧
            ∀ m', (VkceVolAreaAccAt pAcc (vkceAccPolyVolArea acc0 tris resetAcc.toNat) ⋆ R) m' →
              Q (BitVec.ofNat 64 vkceOk, ()) m') ∨
           (¬ ((resetAcc.toNat = 0 → VkceAccInRange acc0) ∧ (∀ t ∈ tris, VkceTri3Valid t)) ∧
            Q (BitVec.ofNat 64 vkceErrDegenerate, ()) m))

/-- Fn 17 [EXPORT]: `brep_vkce_merge_shell_vol_bounds(shells, n_shells, out) -> rc`. -/
@[expose] public def vkceMergeShellVolBoundsSpec : Spec [i64, i64, i64] [i64] :=
  fun (pShells, nShells, pOut, ()) m Q _ =>
    if pShells = 0#64 ∨ pOut = 0#64 then
      Q (BitVec.ofNat 64 vkceErrDegenerate, ()) m
    else if nShells.toNat = 0 ∨ vkceMaxShells < nShells.toNat then
      Q (BitVec.ofNat 64 vkceErrDegenerate, ()) m
    else
      ∃ (shells : List VkceShellDescModel) (R : Mem 64 → Prop) (mR : Mem 64),
        R mR ∧
        shells.length = nShells.toNat ∧
        VkceShellDescRoArrayAt pShells shells mR ∧
        (VkceWord64Slots pOut 18 ⋆ Eq mR) m ∧
        let (rc, res) := vkceMergeShellsEval shells
        if rc = vkceOk then
          ∀ m', (VkceMergedSolidAt pOut res ⋆ R) m' →
            Q (BitVec.ofNat 64 vkceOk, ()) m'
        else
          Q (BitVec.ofNat 64 rc, ()) m

/-! ## 3. Canonical Module Spec Table (`17` entries, exact order matching `Src`) -/

@[expose] public def vkceSpecs : List SpecEntry :=
  [ ⟨"brep_vkce_umul64_hi", [i64, i64], [i64], vkceUmul64HiSpec, false⟩
  , ⟨"brep_vkce_mul128_hi", [i64, i64], [i64], vkceMul128HiSpec, false⟩
  , ⟨"brep_vkce_cmp_mul128", [i64, i64, i64, i64], [i64], vkceCmpMul128Spec, false⟩
  , ⟨"brep_vkce_add_i128", [i64, i64, i64], [i64], vkceAddI128Spec, false⟩
  , ⟨"brep_vkce_sub_i128", [i64, i64, i64], [i64], vkceSubI128Spec, false⟩
  , ⟨"brep_vkce_isqrt64", [i64], [i64], vkceIsqrt64Spec, false⟩
  , ⟨"brep_vkce_floor_div", [i64, i64], [i64], vkceFloorDivSpec, false⟩
  , ⟨"brep_vkce_cmp_angle", [i64, i64, i64, i64], [i64], vkceCmpAngleSpec, false⟩
  , ⟨"brep_vkce_segs_noncrossing", [i64, i64, i64], [i64], vkceSegsNoncrossingSpec, false⟩
  , ⟨"brep_vkce_arrange_link_verts", [i64, i64, i64, i64], [i64],
      vkceArrangeLinkVertsSpec, false⟩
  , ⟨"brep_vkce_arrange_uv_2d", [i64, i64, i64, i64, i64], [i64],
      vkceArrangeUv2dSpec, false⟩
  , ⟨"brep_vkce_uv_point_winding", [i64, i64, i64, i64, i64], [i64],
      vkceUvPointWindingSpec, false⟩
  , ⟨"brep_vkce_check_surf", [i64], [i64], vkceCheckSurfSpec, false⟩
  , ⟨"brep_vkce_surf_tol_ok_q", [i64, i64, i64, i64], [i64], vkceSurfTolOkQSpec, false⟩
  , ⟨"brep_vkce_certify_ssi_monotone_chain", [i64, i64, i64, i64, i64], [i64],
      vkceCertifySsiMonotoneChainSpec, false⟩
  , ⟨"brep_vkce_accumulate_poly_vol_area", [i64, i64, i64, i64], [i64],
      vkceAccumulatePolyVolAreaSpec, false⟩
  , ⟨"brep_vkce_merge_shell_vol_bounds", [i64, i64, i64], [i64],
      vkceMergeShellVolBoundsSpec, false⟩
  ]

end LeanQbe.T.Examples.BRep.Spec
