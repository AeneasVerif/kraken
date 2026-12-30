/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.VKernelSsiTrace

/-!
# 100% Tier-1 Full Functional `Spec.XFree` Contracts for `NativeBRepVKernelSsiTrace`
  (`BRep/Spec/VKernelSsiTrace.lean`)

Exit-insensitive (`Spec.XFree`), **100% Tier-1 full functional** separation-logic contracts for
ALL `19` pure-GPR dual-arch (`Amd64` + `Arm64`) functions (`6` exported + `13` internal helpers,
every function `<= 5` GPR args) in `BRep/Src/VKernelSsiTrace.lean` (**ZERO** Tier-2 shortcuts,
**ZERO** unconstrained `∃ R'` frame drops, exact total-correctness postconditions matching
`Ref/VKernelSsiTrace.lean` word-for-word).

Strictly `[P-Spec]`-clean (`0` theorems/proofs, `0` `Proof.*` or cross-`Spec` imports, `0` blanket
`public section`, `100%` `@[expose]`, strict `vkst*` / `Vkst*` public prefix for `[M7]`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Reusable Word-Slot & Struct/Array Layout Predicates (`Vkst*`) -/

/-- Writable uninitialized `n`-word `u64` array slot at `base`. -/
@[expose] public def VkstWord64Slots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => (fun m => ∃ w : BitVec 64, cell64 base w m) ⋆
              VkstWord64Slots (base + 8#64) n

/-- Owned 16-byte `BrepVkabI128` at `p`. -/
@[expose] public def VkstI128At (p : BitVec 64) (v : VkabI128Model) (m : Mem 64) : Prop :=
  v.lo < 2 ^ 64 ∧ vkstInI64 v.hi ∧
  (cell64 p (BitVec.ofNat 64 v.lo) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 v.hi)) m

/-- Read-only 16-byte `BrepVkabI128` at `p`. -/
@[expose] public def VkstI128RoAt (p : BitVec 64) (v : VkabI128Model) (m : Mem 64) : Prop :=
  v.lo < 2 ^ 64 ∧ vkstInI64 v.hi ∧
  loadVal m i64 p = some (BitVec.ofNat 64 v.lo) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 v.hi)

/-- Field-range invariant for 128-byte `BrepVkabSurf`. -/
@[expose] public def VkstSurfInRange (s : VkabSurfModel) : Prop :=
  s.surfId < 2 ^ 32 ∧ s.kind < 2 ^ 32 ∧ s.frameScale < 2 ^ 64 ∧
  vkstInI64 s.cx ∧ vkstInI64 s.cy ∧ vkstInI64 s.cz ∧
  vkstInI64 s.ux ∧ vkstInI64 s.uy ∧ vkstInI64 s.uz ∧
  vkstInI64 s.vx ∧ vkstInI64 s.vy ∧ vkstInI64 s.vz ∧
  vkstInI64 s.wx ∧ vkstInI64 s.wy ∧ vkstInI64 s.wz ∧
  vkstInI64 s.r1 ∧ vkstInI64 s.r2

/-- Read-only 128-byte `BrepVkabSurf` at `p`. -/
@[expose] public def VkstSurfRoAt (p : BitVec 64) (s : VkabSurfModel) (m : Mem 64) : Prop :=
  VkstSurfInRange s ∧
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

/-- Owned 32-byte `BrepVkstRatPt3` at `p`. -/
@[expose] public def VkstRatPt3At (p : BitVec 64) (pt : VkstRatPt3Model) (m : Mem 64) : Prop :=
  vkstInI64 pt.xQ ∧ vkstInI64 pt.yQ ∧ vkstInI64 pt.zQ ∧ pt.q < 2 ^ 64 ∧
  (cell64 p (BitVec.ofInt 64 pt.xQ) ⋆
   cell64 (p + 8#64) (BitVec.ofInt 64 pt.yQ) ⋆
   cell64 (p + 16#64) (BitVec.ofInt 64 pt.zQ) ⋆
   cell64 (p + 24#64) (BitVec.ofNat 64 pt.q)) m

/-- Read-only 32-byte `BrepVkstRatPt3` at `p`. -/
@[expose] public def VkstRatPt3RoAt (p : BitVec 64) (pt : VkstRatPt3Model) (m : Mem 64) : Prop :=
  vkstInI64 pt.xQ ∧ vkstInI64 pt.yQ ∧ vkstInI64 pt.zQ ∧ pt.q < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pt.xQ) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pt.yQ) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 pt.zQ) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 pt.q)

/-- Writable `BrepVkstRatPt3` array at `base`. -/
@[expose] public def VkstRatPt3ArrayAt (base : BitVec 64) : List VkstRatPt3Model → Mem 64 → Prop
  | [] => emp
  | pt :: rest => VkstRatPt3At base pt ⋆ VkstRatPt3ArrayAt (base + 32#64) rest

/-- Writable uninitialized `n`-element `BrepVkstRatPt3` buffer at `base`. -/
@[expose] public def VkstRatPt3Slots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkstWord64Slots base 4 ⋆ VkstRatPt3Slots (base + 32#64) n

/-- Read-only `BrepVkstRatPt3` array at `base`. -/
@[expose] public def VkstRatPt3RoArrayAt (base : BitVec 64) (pts : List VkstRatPt3Model)
    (m : Mem 64) : Prop :=
  ∀ k, (hk : k < pts.length) →
    VkstRatPt3RoAt (base + BitVec.ofNat 64 (32 * k)) pts[k] m

/-- Owned 96-byte `BrepVkstSurfGradOut` at `p`. -/
@[expose] public def VkstSurfGradOutAt (p : BitVec 64) (o : VkstSurfGradOutModel)
    (m : Mem 64) : Prop :=
  vkstInI64 o.valSgn ∧ o.qScale < 2 ^ 64 ∧ o.gScale < 2 ^ 64 ∧ o.gradNz < 2 ^ 64 ∧
  (VkstI128At p o.val ⋆
   VkstI128At (p + 16#64) o.gx ⋆
   VkstI128At (p + 32#64) o.gy ⋆
   VkstI128At (p + 48#64) o.gz ⋆
   cell64 (p + 64#64) (BitVec.ofInt 64 o.valSgn) ⋆
   cell64 (p + 72#64) (BitVec.ofNat 64 o.qScale) ⋆
   cell64 (p + 80#64) (BitVec.ofNat 64 o.gScale) ⋆
   cell64 (p + 88#64) (BitVec.ofNat 64 o.gradNz)) m

/-- Owned 304-byte `BrepVkstTangentOut` at `p` (112B fields + 192B embedded scratch). -/
@[expose] public def VkstTangentOutAt (p : BitVec 64) (o : VkstTangentOutModel)
    (m : Mem 64) : Prop :=
  vkstInI64 o.gax ∧ vkstInI64 o.gay ∧ vkstInI64 o.gaz ∧
  vkstInI64 o.gbx ∧ vkstInI64 o.gby ∧ vkstInI64 o.gbz ∧
  vkstInI64 o.tx ∧ vkstInI64 o.ty ∧ vkstInI64 o.tz ∧
  o.status < 2 ^ 64 ∧ o.gaScale < 2 ^ 64 ∧ o.gbScale < 2 ^ 64 ∧
  (cell64 p (BitVec.ofInt 64 o.gax) ⋆
   cell64 (p + 8#64) (BitVec.ofInt 64 o.gay) ⋆
   cell64 (p + 16#64) (BitVec.ofInt 64 o.gaz) ⋆
   cell64 (p + 24#64) (BitVec.ofInt 64 o.gbx) ⋆
   cell64 (p + 32#64) (BitVec.ofInt 64 o.gby) ⋆
   cell64 (p + 40#64) (BitVec.ofInt 64 o.gbz) ⋆
   cell64 (p + 48#64) (BitVec.ofInt 64 o.tx) ⋆
   cell64 (p + 56#64) (BitVec.ofInt 64 o.ty) ⋆
   cell64 (p + 64#64) (BitVec.ofInt 64 o.tz) ⋆
   VkstI128At (p + 72#64) o.normSq ⋆
   cell64 (p + 88#64) (BitVec.ofNat 64 o.status) ⋆
   cell64 (p + 96#64) (BitVec.ofNat 64 o.gaScale) ⋆
   cell64 (p + 104#64) (BitVec.ofNat 64 o.gbScale) ⋆
   VkstWord64Slots (p + 112#64) 24) m

/-- Read-only tangent vector `(tx, ty, tz)` at `p + 48..64` inside `BrepVkstTangentOut`. -/
@[expose] public def VkstTangentVecRoAt (p : BitVec 64) (tx ty tz : Int) (m : Mem 64) : Prop :=
  vkstInI64 tx ∧ vkstInI64 ty ∧ vkstInI64 tz ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 tx) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 ty) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 tz)

/-- Read-only 48-byte `BrepVkstNewtonCfg` at `p`. -/
@[expose] public def VkstNewtonCfgRoAt (p : BitVec 64) (c : VkstNewtonCfgModel)
    (m : Mem 64) : Prop :=
  c.qOut < 2 ^ 64 ∧ c.tolANum < 2 ^ 64 ∧ c.tolADen < 2 ^ 64 ∧
  c.tolBNum < 2 ^ 64 ∧ c.tolBDen < 2 ^ 64 ∧ c.maxIters < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 c.qOut) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 c.tolANum) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 c.tolADen) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 c.tolBNum) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 c.tolBDen) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 c.maxIters)

/-- Owned 368-byte `BrepVkstNewtonOut` at `p` (96B fields + 272B embedded scratch). -/
@[expose] public def VkstNewtonOutAt (p : BitVec 64) (o : VkstNewtonOutModel)
    (m : Mem 64) : Prop :=
  o.itersUsed < 2 ^ 64 ∧ o.certified < 2 ^ 64 ∧
  (VkstRatPt3At p o.pOut ⋆
   VkstI128At (p + 32#64) o.detG ⋆
   VkstI128At (p + 48#64) o.alphaNum ⋆
   VkstI128At (p + 64#64) o.betaNum ⋆
   cell64 (p + 80#64) (BitVec.ofNat 64 o.itersUsed) ⋆
   cell64 (p + 88#64) (BitVec.ofNat 64 o.certified) ⋆
   VkstWord64Slots (p + 96#64) 34) m

/-- Read-only 176-byte `BrepVkstMarchCfg` at `p`. -/
@[expose] public def VkstMarchCfgRoAt (p : BitVec 64) (c : VkstMarchCfgModel)
    (m : Mem 64) : Prop :=
  vkstInI64 c.dirSgn ∧ c.hNum < 2 ^ 64 ∧ c.hDen < 2 ^ 64 ∧
  vkstInI64 c.xmin ∧ vkstInI64 c.ymin ∧ vkstInI64 c.zmin ∧
  vkstInI64 c.xmax ∧ vkstInI64 c.ymax ∧ vkstInI64 c.zmax ∧
  c.maxSteps < 2 ^ 64 ∧ c.stepMaxSq < 2 ^ 64 ∧ c.closeTolSq < 2 ^ 64 ∧
  c.tolANum < 2 ^ 64 ∧ c.tolADen < 2 ^ 64 ∧ c.tolBNum < 2 ^ 64 ∧ c.tolBDen < 2 ^ 64 ∧
  c.newtonIters < 2 ^ 64 ∧ c.outCap < 2 ^ 64 ∧
  VkstRatPt3RoAt p c.pStart m ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 c.dirSgn) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 c.hNum) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 c.hDen) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 c.xmin) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 c.ymin) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 c.zmin) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 c.xmax) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 c.ymax) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 c.zmax) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofNat 64 c.maxSteps) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofNat 64 c.stepMaxSq) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofNat 64 c.closeTolSq) ∧
  loadVal m i64 (p + 128#64) = some (BitVec.ofNat 64 c.tolANum) ∧
  loadVal m i64 (p + 136#64) = some (BitVec.ofNat 64 c.tolADen) ∧
  loadVal m i64 (p + 144#64) = some (BitVec.ofNat 64 c.tolBNum) ∧
  loadVal m i64 (p + 152#64) = some (BitVec.ofNat 64 c.tolBDen) ∧
  loadVal m i64 (p + 160#64) = some (BitVec.ofNat 64 c.newtonIters) ∧
  loadVal m i64 (p + 168#64) = some (BitVec.ofNat 64 c.outCap)

/-- Owned 816-byte `BrepVkstMarchOut` at `p` (64B summary + 752B embedded scratch). -/
@[expose] public def VkstMarchOutAt (p : BitVec 64) (o : VkstMarchOutModel)
    (m : Mem 64) : Prop :=
  o.nPts < 2 ^ 64 ∧ o.stopReason < 2 ^ 64 ∧
  vkstInI64 o.lastTx ∧ vkstInI64 o.lastTy ∧ vkstInI64 o.lastTz ∧
  o.closedFlag < 2 ^ 64 ∧ o.pad0 < 2 ^ 64 ∧ o.pad1 < 2 ^ 64 ∧
  (cell64 p (BitVec.ofNat 64 o.nPts) ⋆
   cell64 (p + 8#64) (BitVec.ofNat 64 o.stopReason) ⋆
   cell64 (p + 16#64) (BitVec.ofInt 64 o.lastTx) ⋆
   cell64 (p + 24#64) (BitVec.ofInt 64 o.lastTy) ⋆
   cell64 (p + 32#64) (BitVec.ofInt 64 o.lastTz) ⋆
   cell64 (p + 40#64) (BitVec.ofNat 64 o.closedFlag) ⋆
   cell64 (p + 48#64) (BitVec.ofNat 64 o.pad0) ⋆
   cell64 (p + 56#64) (BitVec.ofNat 64 o.pad1) ⋆
   VkstWord64Slots (p + 64#64) 94) m

/-- Read-only 32-byte `BrepVkstPlane` at `p`. -/
@[expose] public def VkstPlaneRoAt (p : BitVec 64) (pl : VkstPlaneModel) (m : Mem 64) : Prop :=
  vkstInI64 pl.ax ∧ vkstInI64 pl.ay ∧ vkstInI64 pl.az ∧ vkstInI64 pl.d ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pl.ax) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pl.ay) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 pl.az) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 pl.d)

/-- Read-only `BrepVkstPlane` array at `base`. -/
@[expose] public def VkstPlaneRoArrayAt (base : BitVec 64) (planes : List VkstPlaneModel)
    (m : Mem 64) : Prop :=
  ∀ k, (hk : k < planes.length) →
    VkstPlaneRoAt (base + BitVec.ofNat 64 (32 * k)) planes[k] m

/-- Owned 32-byte `BrepVkstSplitEvt` at `p`. -/
@[expose] public def VkstSplitEvtAt (p : BitVec 64) (e : VkstSplitEvtModel) (m : Mem 64) : Prop :=
  e.sampleIdx < 2 ^ 64 ∧ e.kind < 2 ^ 64 ∧ e.planeIdx < 2 ^ 64 ∧ e.pad < 2 ^ 64 ∧
  (cell64 p (BitVec.ofNat 64 e.sampleIdx) ⋆
   cell64 (p + 8#64) (BitVec.ofNat 64 e.kind) ⋆
   cell64 (p + 16#64) (BitVec.ofNat 64 e.planeIdx) ⋆
   cell64 (p + 24#64) (BitVec.ofNat 64 e.pad)) m

/-- Writable `BrepVkstSplitEvt` array at `base`. -/
@[expose] public def VkstSplitEvtArrayAt (base : BitVec 64) :
    List VkstSplitEvtModel → Mem 64 → Prop
  | [] => emp
  | e :: rest => VkstSplitEvtAt base e ⋆ VkstSplitEvtArrayAt (base + 32#64) rest

/-- Writable uninitialized `n`-element `BrepVkstSplitEvt` buffer at `base`. -/
@[expose] public def VkstSplitEvtSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkstWord64Slots base 4 ⋆ VkstSplitEvtSlots (base + 32#64) n

/-- Read-only 48-byte `BrepVkstSplitIn` at `p`. -/
@[expose] public def VkstSplitInRoAt (p : BitVec 64) (ptsPtr : BitVec 64) (nPts : Nat)
    (plPtr : BitVec 64) (nPlanes outCap pad : Nat) (m : Mem 64) : Prop :=
  nPts < 2 ^ 64 ∧ nPlanes < 2 ^ 64 ∧ outCap < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
  loadVal m i64 p = some ptsPtr ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 nPts) ∧
  loadVal m i64 (p + 16#64) = some plPtr ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 nPlanes) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 outCap) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 pad)

/-- Owned 320-byte `BrepVkstSplitOut` at `p` (16B summary + 304B embedded scratch). -/
@[expose] public def VkstSplitOutAt (p : BitVec 64) (nSplits : Nat) (m : Mem 64) : Prop :=
  nSplits < 2 ^ 64 ∧
  (cell64 p (BitVec.ofNat 64 nSplits) ⋆
   cell64 (p + 8#64) 0#64 ⋆
   VkstWord64Slots (p + 16#64) 38) m

/-- Read-only 144-byte `BrepVkstHermiteIn` at `p`. -/
@[expose] public def VkstHermiteInRoAt (p : BitVec 64) (h : VkstHermiteInModel)
    (m : Mem 64) : Prop :=
  vkstInI64 h.t0x ∧ vkstInI64 h.t0y ∧ vkstInI64 h.t0z ∧ h.pad0 < 2 ^ 64 ∧
  vkstInI64 h.t1x ∧ vkstInI64 h.t1y ∧ vkstInI64 h.t1z ∧
  h.cNum < 2 ^ 64 ∧ h.cDen < 2 ^ 64 ∧ h.pad1 < 2 ^ 64 ∧
  VkstRatPt3RoAt p h.p0 m ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 h.t0x) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 h.t0y) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 h.t0z) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 h.pad0) ∧
  VkstRatPt3RoAt (p + 64#64) h.p1 m ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 h.t1x) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 h.t1y) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 h.t1z) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofNat 64 h.cNum) ∧
  loadVal m i64 (p + 128#64) = some (BitVec.ofNat 64 h.cDen) ∧
  loadVal m i64 (p + 136#64) = some (BitVec.ofNat 64 h.pad1)

/-- Owned 160-byte `BrepVkstBezierOut` at `p`. -/
@[expose] public def VkstBezierOutAt (p : BitVec 64) (b : VkstBezierOutModel)
    (m : Mem 64) : Prop :=
  vkstInI64 b.b0x ∧ vkstInI64 b.b0y ∧ vkstInI64 b.b0z ∧
  vkstInI64 b.b1x ∧ vkstInI64 b.b1y ∧ vkstInI64 b.b1z ∧
  vkstInI64 b.b2x ∧ vkstInI64 b.b2y ∧ vkstInI64 b.b2z ∧
  vkstInI64 b.b3x ∧ vkstInI64 b.b3y ∧ vkstInI64 b.b3z ∧
  b.wDen < 2 ^ 64 ∧
  vkstInI64 b.minX ∧ vkstInI64 b.minY ∧ vkstInI64 b.minZ ∧
  vkstInI64 b.maxX ∧ vkstInI64 b.maxY ∧ vkstInI64 b.maxZ ∧
  b.pad < 2 ^ 64 ∧
  (cell64 p (BitVec.ofInt 64 b.b0x) ⋆
   cell64 (p + 8#64) (BitVec.ofInt 64 b.b0y) ⋆
   cell64 (p + 16#64) (BitVec.ofInt 64 b.b0z) ⋆
   cell64 (p + 24#64) (BitVec.ofInt 64 b.b1x) ⋆
   cell64 (p + 32#64) (BitVec.ofInt 64 b.b1y) ⋆
   cell64 (p + 40#64) (BitVec.ofInt 64 b.b1z) ⋆
   cell64 (p + 48#64) (BitVec.ofInt 64 b.b2x) ⋆
   cell64 (p + 56#64) (BitVec.ofInt 64 b.b2y) ⋆
   cell64 (p + 64#64) (BitVec.ofInt 64 b.b2z) ⋆
   cell64 (p + 72#64) (BitVec.ofInt 64 b.b3x) ⋆
   cell64 (p + 80#64) (BitVec.ofInt 64 b.b3y) ⋆
   cell64 (p + 88#64) (BitVec.ofInt 64 b.b3z) ⋆
   cell64 (p + 96#64) (BitVec.ofNat 64 b.wDen) ⋆
   cell64 (p + 104#64) (BitVec.ofInt 64 b.minX) ⋆
   cell64 (p + 112#64) (BitVec.ofInt 64 b.minY) ⋆
   cell64 (p + 120#64) (BitVec.ofInt 64 b.minZ) ⋆
   cell64 (p + 128#64) (BitVec.ofInt 64 b.maxX) ⋆
   cell64 (p + 136#64) (BitVec.ofInt 64 b.maxY) ⋆
   cell64 (p + 144#64) (BitVec.ofInt 64 b.maxZ) ⋆
   cell64 (p + 152#64) (BitVec.ofNat 64 b.pad)) m

/-! ## 2. Exact 100% Tier-1 `Spec.XFree` Contracts (Fns 1..19) -/

/-- Fn 1: `brep_vkst_umul64_hi(ua, ub) -> floor((ua * ub) / 2^64)`. -/
@[expose] public def vkstUmul64HiSpec : Spec [i64, i64] [i64] :=
  fun (ua, ub, ()) m Q _ =>
    Q (BitVec.ofNat 64 (vkstUmul64Hi ua.toNat ub.toNat), ()) m

/-- Fn 2: `brep_vkst_mul128_hi(a, b) -> floor((a * b) / 2^64)`. -/
@[expose] public def vkstMul128HiSpec : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ =>
    Q (BitVec.ofInt 64 (vkstMul128Hi a.toInt b.toInt), ()) m

/-- Fn 3: `brep_vkst_add_i128(acc, lo, hi) -> 1`. -/
@[expose] public def vkstAddI128Spec : Spec [i64, i64, i64] [i64] :=
  fun (pAcc, lo, hi, ()) m Q _ =>
    ∃ (cur : VkabI128Model) (R : Mem 64 → Prop),
      vkstInI128 (vkabI128Val cur + (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int))) ∧
      (VkstI128At pAcc cur ⋆ R) m ∧
      ∀ m', (VkstI128At pAcc
              (vkabI128OfInt (vkabI128Val cur + (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int))))
              ⋆ R) m' →
        Q (BitVec.ofNat 64 vkstOk, ()) m'

/-- Fn 4: `brep_vkst_sub_i128(acc, lo, hi) -> 1`. -/
@[expose] public def vkstSubI128Spec : Spec [i64, i64, i64] [i64] :=
  fun (pAcc, lo, hi, ()) m Q _ =>
    ∃ (cur : VkabI128Model) (R : Mem 64 → Prop),
      vkstInI128 (vkabI128Val cur - (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int))) ∧
      (VkstI128At pAcc cur ⋆ R) m ∧
      ∀ m', (VkstI128At pAcc
              (vkabI128OfInt (vkabI128Val cur - (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int))))
              ⋆ R) m' →
        Q (BitVec.ofNat 64 vkstOk, ()) m'

/-- Fn 5: `brep_vkst_mul_i128_i64(a, b, out) -> 1` (supports both disjoint and aliasing `out=a`). -/
@[expose] public def vkstMulI128I64Spec : Spec [i64, i64, i64] [i64] :=
  fun (pA, b, pOut, ()) m Q _ =>
    ∃ (a : VkabI128Model) (R : Mem 64 → Prop),
      vkstInI128 (vkabI128Val a * b.toInt) ∧
      VkstI128RoAt pA a m ∧
      (VkstWord64Slots pOut 2 ⋆ R) m ∧
      ∀ m', (VkstI128At pOut (vkabI128OfInt (vkabI128Val a * b.toInt)) ⋆ R) m' →
        Q (BitVec.ofNat 64 vkstOk, ()) m'

/-- Fn 6: `brep_vkst_div_round_i128(num, den) -> round(num / den)`. -/
@[expose] public def vkstDivRoundI128Spec : Spec [i64, i64] [i64] :=
  fun (pNum, pDen, ()) m Q _ =>
    ∃ (num den : VkabI128Model),
      VkstI128RoAt pNum num m ∧ VkstI128RoAt pDen den m ∧
      -(2 ^ 126 : Int) < vkabI128Val num ∧ vkabI128Val num < (2 ^ 126 : Int) ∧
      0 < vkabI128Val den ∧ vkabI128Val den < (2 ^ 126 : Int) ∧
      Q (BitVec.ofInt 64 (vkstDivRound128 (vkabI128Val num) (vkabI128Val den)), ()) m

/-- Fn 7: `brep_vkst_isqrt64(n) -> floor(sqrt(n))`. -/
@[expose] public def vkstIsqrt64Spec : Spec [i64] [i64] :=
  fun (n, ()) m Q _ =>
    Q (BitVec.ofNat 64 (vkstIsqrt64 n.toNat), ()) m

/-- Fn 8: `brep_vkst_floor_div_u64(num, den) -> floor(num / den)`. -/
@[expose] public def vkstFloorDivU64Spec : Spec [i64, i64] [i64] :=
  fun (num, den, ()) m Q _ =>
    1 ≤ den.toNat ∧ den.toNat ≤ 2 ^ 30 ∧
    -(2 ^ 60 : Int) ≤ num.toInt ∧ num.toInt ≤ (2 ^ 60 : Int) ∧
    Q (BitVec.ofInt 64 (vkstFloorDivU64 num.toInt den.toNat), ()) m

/-- Fn 9: `brep_vkst_check_surf(s) -> 1 | 3`. -/
@[expose] public def vkstCheckSurfSpec : Spec [i64] [i64] :=
  fun (pSurf, ()) m Q _ =>
    if pSurf = 0#64 then
      Q (BitVec.ofNat 64 vkstErrDegenerate, ()) m
    else
      ∃ s : VkabSurfModel,
        VkstSurfRoAt pSurf s m ∧
        ∀ rc : BitVec 64,
          (rc = BitVec.ofNat 64 vkstOk ∨ rc = BitVec.ofNat 64 vkstErrDegenerate) →
          (rc = BitVec.ofNat 64 vkstOk ↔ VkabSurfValid s) →
          Q (rc, ()) m

/-- Fn 10: `brep_vkst_i128_abs_le_tol(val, q_scale, tol_num, tol_den) -> 1 | 0`. -/
@[expose] public def vkstI128AbsLeTolSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pVal, qScale, tolNum, tolDen, ()) m Q _ =>
    ∃ v : VkabI128Model,
      VkstI128RoAt pVal v m ∧
      -(2 ^ 126 : Int) < vkabI128Val v ∧ vkabI128Val v < (2 ^ 126 : Int) ∧
      1 ≤ qScale.toNat ∧ qScale.toNat ≤ 2 ^ 32 ∧
      tolNum.toNat ≤ vkstMaxTol ∧ 1 ≤ tolDen.toNat ∧ tolDen.toNat ≤ vkstMaxTol ∧
      Q (BitVec.ofNat 64
          (if vkstAbsLeTolB (vkabI128Val v) qScale.toNat tolNum.toNat tolDen.toNat
           then 1 else 0), ()) m

/-- Fn 11 [EXPORT]: `brep_vkst_eval_surf_grad_q(s, pt, out) -> 1 | 3`. -/
@[expose] public def vkstEvalSurfGradQSpec : Spec [i64, i64, i64] [i64] :=
  fun (pSurf, pPt, pOut, ()) m Q _ =>
    if pSurf = 0#64 ∨ pPt = 0#64 ∨ pOut = 0#64 then
      Q (BitVec.ofNat 64 vkstErrDegenerate, ()) m
    else
      ∃ (s : VkabSurfModel) (pt : VkstRatPt3Model) (R : Mem 64 → Prop) (mR : Mem 64),
        R mR ∧
        VkstSurfRoAt pSurf s mR ∧ VkstRatPt3RoAt pPt pt mR ∧
        (VkstWord64Slots pOut 12 ⋆ Eq mR) m ∧
        ((VkstSurfEvalQValid s pt ∧
          ∀ m', (VkstSurfGradOutAt pOut (vkstEvalSurfGradOut s pt) ⋆ R) m' →
            Q (BitVec.ofNat 64 vkstOk, ()) m') ∨
         (¬ VkstSurfEvalQValid s pt ∧
          Q (BitVec.ofNat 64 vkstErrDegenerate, ()) m))

/-- Fn 12 [EXPORT]: `brep_vkst_ssi_tangent_q(sa, sb, pt, out) -> 1 | 3 | 6`. -/
@[expose] public def vkstSsiTangentQSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pSa, pSb, pPt, pOut, ()) m Q _ =>
    if pSa = 0#64 ∨ pSb = 0#64 ∨ pPt = 0#64 ∨ pOut = 0#64 then
      Q (BitVec.ofNat 64 vkstErrDegenerate, ()) m
    else
      ∃ (sa sb : VkabSurfModel) (pt : VkstRatPt3Model) (R : Mem 64 → Prop) (mR : Mem 64),
        R mR ∧ pOut.toNat + 304 < 2 ^ 64 ∧
        VkstSurfRoAt pSa sa mR ∧ VkstSurfRoAt pSb sb mR ∧ VkstRatPt3RoAt pPt pt mR ∧
        (VkstWord64Slots pOut 38 ⋆ Eq mR) m ∧
        ((VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt ∧
          let (rc, res) := vkstSsiTangentEval sa sb pt
          if rc = vkstOk then
            ∀ m', (VkstTangentOutAt pOut res ⋆ R) m' →
              Q (BitVec.ofNat 64 vkstOk, ()) m'
          else
            ∀ m', (VkstWord64Slots pOut 38 ⋆ R) m' →
              Q (BitVec.ofNat 64 rc, ()) m') ∨
         (¬ (VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt) ∧
          ∀ m', (VkstWord64Slots pOut 38 ⋆ R) m' →
            Q (BitVec.ofNat 64 vkstErrDegenerate, ()) m'))

/-- Fn 13: `brep_vkst_newton_axis_delta(out, ga_c, gb_c, q_out) -> delta`. -/
@[expose] public def vkstNewtonAxisDeltaSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pOut, gaC, gbC, qOut, ()) m Q _ =>
    ∃ (alpha beta den : VkabI128Model) (R : Mem 64 → Prop),
      -(6 * 2 ^ 86 : Int) ≤ vkabI128Val alpha ∧ vkabI128Val alpha ≤ (6 * 2 ^ 86 : Int) ∧
      -(6 * 2 ^ 86 : Int) ≤ vkabI128Val beta ∧ vkabI128Val beta ≤ (6 * 2 ^ 86 : Int) ∧
      vkstInGrad gaC.toInt ∧ vkstInGrad gbC.toInt ∧
      1 ≤ qOut.toNat ∧ qOut.toNat ≤ vkstMaxQ ∧
      0 < vkabI128Val den ∧ vkabI128Val den < (2 ^ 126 : Int) ∧
      (VkstI128At (pOut + 48#64) alpha ⋆
       VkstI128At (pOut + 64#64) beta ⋆
       VkstI128At (pOut + 320#64) den ⋆
       VkstWord64Slots (pOut + 336#64) 4 ⋆ R) m ∧
      ∀ m',
        (VkstI128At (pOut + 48#64) alpha ⋆
         VkstI128At (pOut + 64#64) beta ⋆
         VkstI128At (pOut + 320#64) den ⋆
         VkstWord64Slots (pOut + 336#64) 4 ⋆ R) m' →
        Q (BitVec.ofInt 64
            (vkstDivRound128
              ((vkabI128Val alpha * gaC.toInt + vkabI128Val beta * gbC.toInt) *
                (qOut.toNat : Int))
              (vkabI128Val den)), ()) m'

/-- Fn 14 [EXPORT]: `brep_vkst_newton_project_step(sa, sb, p0, cfg, out) -> 1 | 3 | 6`. -/
@[expose] public def vkstNewtonProjectStepSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pSa, pSb, pP0, pCfg, pOut, ()) m Q _ =>
    if pSa = 0#64 ∨ pSb = 0#64 ∨ pP0 = 0#64 ∨ pCfg = 0#64 ∨ pOut = 0#64 then
      Q (BitVec.ofNat 64 vkstErrDegenerate, ()) m
    else
      ∃ (sa sb : VkabSurfModel) (p0 : VkstRatPt3Model) (cfg : VkstNewtonCfgModel)
        (R : Mem 64 → Prop) (mR : Mem 64),
        R mR ∧ pOut.toNat + 368 < 2 ^ 64 ∧
        VkstSurfRoAt pSa sa mR ∧ VkstSurfRoAt pSb sb mR ∧
        VkstRatPt3RoAt pP0 p0 mR ∧ VkstNewtonCfgRoAt pCfg cfg mR ∧
        (VkstWord64Slots pOut 46 ⋆ Eq mR) m ∧
        ((VkstNewtonCfgValid sa sb cfg ∧
          let (rc, res) := vkstNewtonProjectEval sa sb p0 cfg
          if rc = vkstOk then
            ∀ m', (VkstNewtonOutAt pOut res ⋆ R) m' →
              Q (BitVec.ofNat 64 vkstOk, ()) m'
          else
            ∀ m', (VkstWord64Slots pOut 46 ⋆ R) m' →
              Q (BitVec.ofNat 64 rc, ()) m') ∨
         (¬ VkstNewtonCfgValid sa sb cfg ∧
          Q (BitVec.ofNat 64 vkstErrDegenerate, ()) m))

/-- Fn 15: `brep_vkst_dot3_pos(tan, dir_sgn, dx, dy, dz) -> 1 | 0`. -/
@[expose] public def vkstDot3PosSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pTan, dirSgn, dx, dy, dz, ()) m Q _ =>
    ∃ (tx ty tz : Int),
      VkstTangentVecRoAt pTan tx ty tz m ∧
      (dirSgn.toInt = 1 ∨ dirSgn.toInt = -1) ∧
      -(2 ^ 60 : Int) ≤ tx ∧ tx ≤ (2 ^ 60 : Int) ∧
      -(2 ^ 60 : Int) ≤ ty ∧ ty ≤ (2 ^ 60 : Int) ∧
      -(2 ^ 60 : Int) ≤ tz ∧ tz ≤ (2 ^ 60 : Int) ∧
      -(2 ^ 30 : Int) ≤ dx.toInt ∧ dx.toInt ≤ (2 ^ 30 : Int) ∧
      -(2 ^ 30 : Int) ≤ dy.toInt ∧ dy.toInt ≤ (2 ^ 30 : Int) ∧
      -(2 ^ 30 : Int) ≤ dz.toInt ∧ dz.toInt ≤ (2 ^ 30 : Int) ∧
      Q (BitVec.ofNat 64
          (if vkstDot3PosB tx ty tz dirSgn.toInt dx.toInt dy.toInt dz.toInt
           then 1 else 0), ()) m

/-- Fn 16: `brep_vkst_predict_step(cur, tan, cfg, pred) -> 1 | 3`. -/
@[expose] public def vkstPredictStepSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pCur, pTan, pCfg, pPred, ()) m Q _ =>
    ∃ (cur : VkstRatPt3Model) (tx ty tz : Int) (cfg : VkstMarchCfgModel)
      (R : Mem 64 → Prop) (mR : Mem 64),
      R mR ∧
      VkstRatPt3RoAt pCur cur mR ∧ VkstTangentVecRoAt pTan tx ty tz mR ∧
      VkstMarchCfgRoAt pCfg cfg mR ∧
      (VkstWord64Slots pPred 4 ⋆ Eq mR) m ∧
      (cfg.dirSgn = 1 ∨ cfg.dirSgn = -1) ∧
      1 ≤ cfg.hNum ∧ cfg.hNum ≤ vkstMaxH ∧ 1 ≤ cfg.hDen ∧ cfg.hDen ≤ vkstMaxH ∧
      1 ≤ cur.q ∧ cur.q ≤ vkstMaxQ ∧
      vkstInScaledQ cur.q cur.xQ ∧ vkstInScaledQ cur.q cur.yQ ∧ vkstInScaledQ cur.q cur.zQ ∧
      -(2 ^ 60 : Int) ≤ tx ∧ tx ≤ (2 ^ 60 : Int) ∧
      -(2 ^ 60 : Int) ≤ ty ∧ ty ≤ (2 ^ 60 : Int) ∧
      -(2 ^ 60 : Int) ≤ tz ∧ tz ≤ (2 ^ 60 : Int) ∧
      match vkstPredictStepEval cur tx ty tz cfg.dirSgn cfg.hNum cfg.hDen with
      | some pred =>
        ∀ m', (VkstRatPt3At pPred pred ⋆ R) m' →
          Q (BitVec.ofNat 64 vkstOk, ()) m'
      | none =>
        Q (BitVec.ofNat 64 vkstErrDegenerate, ()) m

/-- Fn 17 [EXPORT]: `brep_vkst_march_ssi_segment(sa, sb, cfg, out_pts, out_info) -> rc`. -/
@[expose] public def vkstMarchSsiSegmentSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pSa, pSb, pCfg, pPts, pInfo, ()) m Q _ =>
    if pSa = 0#64 ∨ pSb = 0#64 ∨ pCfg = 0#64 ∨ pPts = 0#64 ∨ pInfo = 0#64 then
      Q (BitVec.ofNat 64 vkstErrDegenerate, ()) m
    else
      ∃ (sa sb : VkabSurfModel) (cfg : VkstMarchCfgModel)
        (R : Mem 64 → Prop) (mR : Mem 64),
        R mR ∧ pInfo.toNat + 816 < 2 ^ 64 ∧ pPts.toNat + 32 * cfg.outCap < 2 ^ 64 ∧
        pCfg.toNat + 176 < 2 ^ 64 ∧
        VkstSurfRoAt pSa sa mR ∧ VkstSurfRoAt pSb sb mR ∧
        VkstMarchCfgRoAt pCfg cfg mR ∧
        (VkstRatPt3Slots pPts cfg.outCap ⋆ VkstWord64Slots pInfo 102 ⋆ Eq mR) m ∧
        (if cfg.outCap = 0 then
           Q (BitVec.ofNat 64 vkstErrCapacity, ()) m
         else
           (¬ VkstMarchCfgValid sa sb cfg ∧
            Q (BitVec.ofNat 64 vkstErrDegenerate, ()) m) ∨
           (VkstMarchCfgValid sa sb cfg ∧ ¬ VkstMarchStartOk sa sb cfg ∧
            ∀ m', (VkstRatPt3Slots pPts cfg.outCap ⋆ VkstWord64Slots pInfo 102 ⋆ R) m' →
              Q (BitVec.ofNat 64 vkstErrCertFail, ()) m') ∨
           (VkstMarchCfgValid sa sb cfg ∧ VkstMarchStartOk sa sb cfg ∧
            let (rc, pts, info) := vkstMarchSsiEval sa sb cfg
            ∀ m',
              (VkstRatPt3ArrayAt pPts pts ⋆
               VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * pts.length))
                 (cfg.outCap - pts.length) ⋆
               VkstMarchOutAt pInfo info ⋆ R) m' →
              Q (BitVec.ofNat 64 rc, ()) m'))

/-- Fn 18 [EXPORT]: `brep_vkst_detect_branch_and_split(sa, sb, inp, out_splits, out_info)`. -/
@[expose] public def vkstDetectBranchAndSplitSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pSa, pSb, pInp, pSplits, pInfo, ()) m Q _ =>
    if pSa = 0#64 ∨ pSb = 0#64 ∨ pInp = 0#64 ∨ pSplits = 0#64 ∨ pInfo = 0#64 then
      Q (BitVec.ofNat 64 vkstErrDegenerate, ()) m
    else
      ∃ (sa sb : VkabSurfModel) (ptsPtr plPtr : BitVec 64)
        (nPts nPlanes outCap pad : Nat)
        (pts : List VkstRatPt3Model) (planes : List VkstPlaneModel)
        (R : Mem 64 → Prop) (mR : Mem 64),
        R mR ∧ pInfo.toNat + 320 < 2 ^ 64 ∧
        VkstSurfRoAt pSa sa mR ∧ VkstSurfRoAt pSb sb mR ∧
        VkstSplitInRoAt pInp ptsPtr nPts plPtr nPlanes outCap pad mR ∧
        (ptsPtr ≠ 0#64 ∧ 2 ≤ nPts ∧ nPts ≤ vkstMaxChain →
          ptsPtr.toNat + 32 * nPts < 2 ^ 64 ∧
          pts.length = nPts ∧ VkstRatPt3RoArrayAt ptsPtr pts mR) ∧
        (0 < nPlanes ∧ nPlanes ≤ vkstMaxPlanes ∧ plPtr ≠ 0#64 →
          planes.length = nPlanes ∧ VkstPlaneRoArrayAt plPtr planes mR) ∧
        (nPlanes = 0 → planes = []) ∧
        (VkstSplitEvtSlots pSplits outCap ⋆ VkstWord64Slots pInfo 40 ⋆ Eq mR) m ∧
        let inputsValid : Prop :=
          ptsPtr ≠ 0#64 ∧ 2 ≤ nPts ∧ nPts ≤ vkstMaxChain ∧ nPlanes ≤ vkstMaxPlanes ∧
          (0 < nPlanes → plPtr ≠ 0#64) ∧ VkabSurfValid sa ∧ VkabSurfValid sb ∧
          (∀ pl ∈ planes, VkstPlaneValid pl) ∧
          (∀ pt ∈ pts, VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt)
        ((¬ inputsValid ∧ Q (BitVec.ofNat 64 vkstErrDegenerate, ()) m) ∨
         (inputsValid ∧
          let (rc, evts) := vkstDetectSplitEval sa sb pts planes outCap
          if rc = vkstOk then
            ∀ m',
              (VkstSplitEvtArrayAt pSplits evts ⋆
               VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * evts.length))
                 (outCap - evts.length) ⋆
               VkstSplitOutAt pInfo evts.length ⋆ R) m' →
              Q (BitVec.ofNat 64 vkstOk, ()) m'
          else
            ∀ m', (VkstSplitEvtSlots pSplits outCap ⋆ VkstWord64Slots pInfo 40 ⋆ R) m' →
              Q (BitVec.ofNat 64 rc, ()) m'))

/-- Fn 19 [EXPORT]: `brep_vkst_fit_hermite_bezier_seg(inp, out) -> 1 | 3`. -/
@[expose] public def vkstFitHermiteBezierSegSpec : Spec [i64, i64] [i64] :=
  fun (pInp, pOut, ()) m Q _ =>
    if pInp = 0#64 ∨ pOut = 0#64 then
      Q (BitVec.ofNat 64 vkstErrDegenerate, ()) m
    else
      ∃ (inp : VkstHermiteInModel) (R : Mem 64 → Prop) (mR : Mem 64),
        R mR ∧
        VkstHermiteInRoAt pInp inp mR ∧
        (VkstWord64Slots pOut 20 ⋆ Eq mR) m ∧
        ((VkstHermiteInValid inp ∧
          ∀ m', (VkstBezierOutAt pOut (vkstFitHermiteBezier inp) ⋆ R) m' →
            Q (BitVec.ofNat 64 vkstOk, ()) m') ∨
         (¬ VkstHermiteInValid inp ∧
          Q (BitVec.ofNat 64 vkstErrDegenerate, ()) m))

/-! ## 3. Canonical Module Spec Table (`19` entries, exact order matching `Src`) -/

@[expose] public def vkstSpecs : List SpecEntry :=
  [ ⟨"brep_vkst_umul64_hi", [i64, i64], [i64], vkstUmul64HiSpec, false⟩
  , ⟨"brep_vkst_mul128_hi", [i64, i64], [i64], vkstMul128HiSpec, false⟩
  , ⟨"brep_vkst_add_i128", [i64, i64, i64], [i64], vkstAddI128Spec, false⟩
  , ⟨"brep_vkst_sub_i128", [i64, i64, i64], [i64], vkstSubI128Spec, false⟩
  , ⟨"brep_vkst_mul_i128_i64", [i64, i64, i64], [i64], vkstMulI128I64Spec, false⟩
  , ⟨"brep_vkst_div_round_i128", [i64, i64], [i64], vkstDivRoundI128Spec, false⟩
  , ⟨"brep_vkst_isqrt64", [i64], [i64], vkstIsqrt64Spec, false⟩
  , ⟨"brep_vkst_floor_div_u64", [i64, i64], [i64], vkstFloorDivU64Spec, false⟩
  , ⟨"brep_vkst_check_surf", [i64], [i64], vkstCheckSurfSpec, false⟩
  , ⟨"brep_vkst_i128_abs_le_tol", [i64, i64, i64, i64], [i64], vkstI128AbsLeTolSpec, false⟩
  , ⟨"brep_vkst_eval_surf_grad_q", [i64, i64, i64], [i64], vkstEvalSurfGradQSpec, false⟩
  , ⟨"brep_vkst_ssi_tangent_q", [i64, i64, i64, i64], [i64], vkstSsiTangentQSpec, false⟩
  , ⟨"brep_vkst_newton_axis_delta", [i64, i64, i64, i64], [i64], vkstNewtonAxisDeltaSpec, false⟩
  , ⟨"brep_vkst_newton_project_step", [i64, i64, i64, i64, i64], [i64],
      vkstNewtonProjectStepSpec, false⟩
  , ⟨"brep_vkst_dot3_pos", [i64, i64, i64, i64, i64], [i64], vkstDot3PosSpec, false⟩
  , ⟨"brep_vkst_predict_step", [i64, i64, i64, i64], [i64], vkstPredictStepSpec, false⟩
  , ⟨"brep_vkst_march_ssi_segment", [i64, i64, i64, i64, i64], [i64],
      vkstMarchSsiSegmentSpec, false⟩
  , ⟨"brep_vkst_detect_branch_and_split", [i64, i64, i64, i64, i64], [i64],
      vkstDetectBranchAndSplitSpec, false⟩
  , ⟨"brep_vkst_fit_hermite_bezier_seg", [i64, i64], [i64], vkstFitHermiteBezierSegSpec, false⟩
  ]

end LeanQbe.T.Examples.BRep.Spec
