/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool

/-!
# Arch-Free `Spec.XFree` Separation-Logic Contracts for Stage V4a Analytic Boolean Engine
  (`BRep/Spec/VKernelAnalyticBool.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `26` pure-GPR dual-arch
(`Amd64` + `Arm64`) functions in `BRep/Src/VKernelAnalyticBool.lean`:
* Layer 1 (`1`–`10`): exact `i128` arithmetic, 5-surface orthonormal validator, exact implicit
  sign & 128-bit gradient, bottom-up CSG DAG classifier, & algebraic ray-parity verifier.
* Layer 2 (`11`–`19`): 2D trim DCEL validator, escalation detector, order-8 contact-jet
  comparator/validator/sorter, Fast-Path 3-cell complex & coincident-wall canceller, `2k`-sheet
  pinch decomposer, `T2b` 3D Collins CAD escalation & Requicha regularizer, & vertex-star balance.
* Layer 3 (`20`–`26`): persistent `TopoName` emitter, capacity-guarded single-cycle loop &
  watertightness validators, `StepExportV3` geometry/scene packer, & top-level orchestrator.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports, `0` cross-`Spec` imports,
`0` blanket `public section`, `<= 12` conjuncts per `pre`/`post`, all public decls prefixed
`vkab*` / `Vkab*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Range Predicates & Memory Layout Predicates (Layer 1) -/

/-- Exact signed 32-bit two's-complement representability (`[-2^31, 2^31 - 1]`). -/
@[expose] public def vkabInI32 (v : Int) : Prop :=
  -(2 ^ 31 : Int) ≤ v ∧ v < 2 ^ 31

/-- Owned 16-byte `BrepVkabI128` at `p`. -/
@[expose] public def VkabI128At (p : BitVec 64) (x : VkabI128Model) : Mem 64 → Prop :=
  fun m =>
    x.lo < 2 ^ 64 ∧ vkabInI64 x.hi ∧
    (cell64 p (BitVec.ofNat 64 x.lo) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 x.hi)) m

/-- Writable uninitialized 16-byte `BrepVkabI128` slot at `p`. -/
@[expose] public def VkabI128Slot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ w0 w1 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1) m

/-- Read-only 32-byte `BrepVkabPt3` at `p`. -/
@[expose] public def VkabPt3RoAt (p : BitVec 64) (pt : VkabPt3Model) (m : Mem 64) : Prop :=
  vkabInI64 pt.x ∧ vkabInI64 pt.y ∧ vkabInI64 pt.z ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pt.x) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pt.y) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 pt.z)

/-- Field-range invariant for `VkabSurfModel`. -/
@[expose] public def VkabSurfInRange (s : VkabSurfModel) : Prop :=
  s.surfId < 2 ^ 32 ∧ s.kind < 2 ^ 32 ∧ s.frameScale < 2 ^ 64 ∧
  vkabInI64 s.cx ∧ vkabInI64 s.cy ∧ vkabInI64 s.cz ∧
  vkabInI64 s.ux ∧ vkabInI64 s.uy ∧ vkabInI64 s.uz ∧
  vkabInI64 s.vx ∧ vkabInI64 s.vy ∧ vkabInI64 s.vz ∧
  vkabInI64 s.wx ∧ vkabInI64 s.wy ∧ vkabInI64 s.wz ∧
  vkabInI64 s.r1 ∧ vkabInI64 s.r2

/-- Read-only 128-byte `BrepVkabSurf` at `p` (V3 `BrepVkSsiSurf` ABI). -/
@[expose] public def VkabSurfRoAt (p : BitVec 64) (s : VkabSurfModel) (m : Mem 64) : Prop :=
  VkabSurfInRange s ∧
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

/-- Read-only contiguous array of 128-byte `BrepVkabSurf` records. -/
@[expose] public def VkabSurfRoArrayAt (base : BitVec 64) (xs : List VkabSurfModel)
    (m : Mem 64) : Prop :=
  xs.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < xs.length),
    base + BitVec.ofNat 64 (128 * i) ≠ 0#64 ∧
    VkabSurfRoAt (base + BitVec.ofNat 64 (128 * i)) (xs[i]'hi) m

/-- Owned 64-byte `BrepVkabGradOut` at `p`. -/
@[expose] public def VkabGradOutAt (p : BitVec 64) (g : VkabGradOutModel) : Mem 64 → Prop :=
  fun m =>
    vkabInI64 g.sign ∧ g.flags < 2 ^ 64 ∧
    (VkabI128At p g.gx ⋆ VkabI128At (p + 16#64) g.gy ⋆ VkabI128At (p + 32#64) g.gz ⋆
     cell64 (p + 48#64) (BitVec.ofInt 64 g.sign) ⋆
     cell64 (p + 56#64) (BitVec.ofNat 64 g.flags)) m

/-- Writable uninitialized 64-byte `BrepVkabGradOut` slot at `p`. -/
@[expose] public def VkabGradOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m

/-- Read-only 64-byte `BrepVkabCsgNode` at `p`. -/
@[expose] public def VkabCsgNodeRoAt (p : BitVec 64) (nd : VkabCsgNodeModel) (m : Mem 64) : Prop :=
  nd.op < 2 ^ 64 ∧ nd.leftIdx < 2 ^ 64 ∧ nd.rightIdx < 2 ^ 64 ∧ nd.hasSlab < 2 ^ 64 ∧
  vkabInI64 nd.zLo ∧ vkabInI64 nd.zHi ∧
  loadVal m i64 p = some (BitVec.ofNat 64 nd.op) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 nd.leftIdx) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 nd.rightIdx) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 nd.hasSlab) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 nd.zLo) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 nd.zHi)

/-- Read-only 32-byte `BrepVkabSolidDesc` header + backing arrays at `p`. -/
@[expose] public def VkabSolidDescRoAt (p : BitVec 64) (sol : VkabSolidDescModel)
    (m : Mem 64) : Prop :=
  ∃ sPtr nPtr : BitVec 64,
    sPtr ≠ 0#64 ∧ nPtr ≠ 0#64 ∧
    sol.surfs.length < 2 ^ 56 ∧ sol.nodes.length < 2 ^ 57 ∧
    loadVal m i64 p = some sPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 sol.surfs.length) ∧
    loadVal m i64 (p + 16#64) = some nPtr ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 sol.nodes.length) ∧
    VkabSurfRoArrayAt sPtr sol.surfs m ∧
    (∀ (i : Nat) (hi : i < sol.nodes.length),
      VkabCsgNodeRoAt (nPtr + BitVec.ofNat 64 (64 * i)) (sol.nodes[i]'hi) m)

/-- Read-only 64-byte `BrepVkabRayQuery` at `p`. -/
@[expose] public def VkabRayQueryRoAt (p : BitVec 64) (r : VkabRayQueryModel) (m : Mem 64) : Prop :=
  vkabInI64 r.px ∧ vkabInI64 r.py ∧ vkabInI64 r.pz ∧
  vkabInI64 r.dx ∧ vkabInI64 r.dy ∧ vkabInI64 r.dz ∧
  loadVal m i64 p = some (BitVec.ofInt 64 r.px) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 r.py) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 r.pz) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 r.dx) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 r.dy) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 r.dz)

/-- Read-only 64-byte `BrepVkabRayHit` at `p`. -/
@[expose] public def VkabRayHitRoAt (p : BitVec 64) (h : VkabRayHitModel) (m : Mem 64) : Prop :=
  h.surfId < 2 ^ 64 ∧ h.faceId < 2 ^ 64 ∧ vkabInI64 h.tNum ∧ h.tDen < 2 ^ 64 ∧
  vkabInI64 h.hitX ∧ vkabInI64 h.hitY ∧ vkabInI64 h.hitZ ∧ h.inTrim < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 h.surfId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 h.faceId) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 h.tNum) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 h.tDen) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 h.hitX) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 h.hitY) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 h.hitZ) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 h.inTrim)

/-- Writable 96-byte `BrepVkabRayOut` slot at `p`. -/
@[expose] public def VkabRayOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 12 ∧ array64 p ws m

/-- Postcondition state of 96-byte `BrepVkabRayOut` at `p` after `ray_classify_point`. -/
@[expose] public def VkabRayOutAt (p : BitVec 64) (cls cnt : Nat) : Mem 64 → Prop :=
  fun m =>
    cls < 2 ^ 64 ∧ cnt < 2 ^ 64 ∧
    (VkabGradOutSlot p ⋆ VkabI128Slot (p + 64#64) ⋆
     cell64 (p + 80#64) (BitVec.ofNat 64 cls) ⋆
     cell64 (p + 88#64) (BitVec.ofNat 64 cnt)) m

/-! ## 2. Memory Layout Predicates (Layer 2: DCEL2D, Jets, Fast-Path, CAD, & Stars) -/

/-- Read-only 64-byte `BrepDcel2DEuler` at `p`. -/
@[expose] public def VkabDcelEulerRoAt (p : BitVec 64) (eu : Dcel2DEulerModel)
    (m : Mem 64) : Prop :=
  eu.nVerts < 2 ^ 64 ∧ eu.nHe < 2 ^ 64 ∧ eu.nFaces < 2 ^ 64 ∧
  eu.nCycles < 2 ^ 64 ∧ eu.nComponents < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 eu.nVerts) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 eu.nHe) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 eu.nFaces) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 eu.nCycles) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 eu.nComponents)

/-- Read-only 32-byte `BrepDcel2DHe` at `p`. -/
@[expose] public def VkabDcelHeRoAt (p : BitVec 64) (e : Dcel2DHeModel) (m : Mem 64) : Prop :=
  e.vFrom < 2 ^ 32 ∧ e.vTo < 2 ^ 32 ∧ e.twin < 2 ^ 32 ∧ e.next < 2 ^ 32 ∧
  e.prev < 2 ^ 32 ∧ e.faceId < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 e.vFrom) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 e.vTo) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 e.twin) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 e.next) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 e.prev) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 e.faceId)

/-- Read-only 32-byte `BrepDcel2DCycle` at `p`. -/
@[expose] public def VkabDcelCycleRoAt (p : BitVec 64) (c : Dcel2DCycleModel)
    (m : Mem 64) : Prop :=
  c.faceId < 2 ^ 32 ∧ c.repHe < 2 ^ 32 ∧ c.cycleLen < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 c.faceId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 c.repHe) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 c.cycleLen)

/-- Read-only 48-byte `BrepVkabDcel2DView` + arrays at `p`. -/
@[expose] public def VkabDcel2DViewRoAt (p : BitVec 64) (eu : Dcel2DEulerModel)
    (hes : List Dcel2DHeModel) (cycles : List Dcel2DCycleModel) (heCap cycCap : Nat)
    (m : Mem 64) : Prop :=
  ∃ euPtr hePtr cycPtr : BitVec 64,
    euPtr ≠ 0#64 ∧ hePtr ≠ 0#64 ∧ cycPtr ≠ 0#64 ∧
    heCap < 2 ^ 64 ∧ cycCap < 2 ^ 64 ∧ hes.length < 2 ^ 58 ∧ cycles.length < 2 ^ 58 ∧
    (eu.nHe ≤ heCap → hes.length = eu.nHe) ∧ (eu.nCycles ≤ cycCap → cycles.length = eu.nCycles) ∧
    loadVal m i64 p = some euPtr ∧
    loadVal m i64 (p + 8#64) = some hePtr ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 heCap) ∧
    loadVal m i64 (p + 24#64) = some cycPtr ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 cycCap) ∧
    VkabDcelEulerRoAt euPtr eu m ∧
    (∀ (i : Nat) (hi : i < hes.length),
      VkabDcelHeRoAt (hePtr + BitVec.ofNat 64 (32 * i)) (hes[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < cycles.length),
      VkabDcelCycleRoAt (cycPtr + BitVec.ofNat 64 (32 * i)) (cycles[i]'hi) m)

/-- Read-only 32-byte `BrepVkabSsiBranchIn` at `p`. -/
@[expose] public def VkabSsiBranchInRoAt (p : BitVec 64) (b : VkabSsiBranchInModel)
    (m : Mem 64) : Prop :=
  b.branchId < 2 ^ 64 ∧ b.maxJetOrd < 2 ^ 64 ∧ b.flags < 2 ^ 64 ∧ b.sectorDeg < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 b.branchId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 b.maxJetOrd) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 b.flags) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 b.sectorDeg)

/-- Read-only 32-byte `BrepVkabVertIn` at `p`. -/
@[expose] public def VkabVertInRoAt (p : BitVec 64) (v : VkabVertInModel) (m : Mem 64) : Prop :=
  v.vertId < 2 ^ 64 ∧ v.surfValence < 2 ^ 64 ∧ v.vertKind < 2 ^ 64 ∧ v.flags < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 v.vertId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 v.surfValence) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 v.vertKind) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 v.flags)

/-- Field-range invariant for 128-byte `BrepAtotalJetSector`. -/
@[expose] public def VkabJetSectorInRange (s : AtotalJetSectorModel) : Prop :=
  vkabInI64 s.tx ∧ vkabInI64 s.ty ∧ s.jetC.length = 8 ∧
  (∀ k : Nat, k < 8 → vkabInI64 (s.jetC.getD k 0)) ∧
  s.jetOrd < 2 ^ 32 ∧ s.surfId < 2 ^ 32 ∧ s.sideFlag < 2 ^ 32 ∧
  s.cellBelow < 2 ^ 32 ∧ s.cellAbove < 2 ^ 32 ∧ s.faceId < 2 ^ 32 ∧
  s.orientBit < 2 ^ 32 ∧ s.branchId < 2 ^ 64 ∧ s.pad < 2 ^ 64

/-- Read-only 128-byte `BrepAtotalJetSector` at `p`. -/
@[expose] public def VkabJetSectorRoAt (p : BitVec 64) (s : AtotalJetSectorModel)
    (m : Mem 64) : Prop :=
  VkabJetSectorInRange s ∧
  loadVal m i64 p = some (BitVec.ofInt 64 s.tx) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 s.ty) ∧
  (∀ k : Nat, k < 8 →
    loadVal m i64 (p + 16#64 + BitVec.ofNat 64 (8 * k)) =
      some (BitVec.ofInt 64 (s.jetC.getD k 0))) ∧
  loadVal m i32 (p + 80#64) = some (BitVec.ofNat 32 s.jetOrd) ∧
  loadVal m i32 (p + 84#64) = some (BitVec.ofNat 32 s.surfId) ∧
  loadVal m i32 (p + 88#64) = some (BitVec.ofNat 32 s.sideFlag) ∧
  loadVal m i32 (p + 92#64) = some (BitVec.ofNat 32 s.cellBelow) ∧
  loadVal m i32 (p + 96#64) = some (BitVec.ofNat 32 s.cellAbove) ∧
  loadVal m i32 (p + 100#64) = some (BitVec.ofNat 32 s.faceId) ∧
  loadVal m i32 (p + 104#64) = some (BitVec.ofNat 32 s.orientBit) ∧
  loadVal m i32 (p + 108#64) = some s.flags ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofNat 64 s.branchId) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofNat 64 s.pad)

/-- Owned mutable 128-byte `BrepAtotalJetSector` at `p`. -/
@[expose] public def VkabJetSectorAt (p : BitVec 64) (s : AtotalJetSectorModel) :
    Mem 64 → Prop :=
  fun m =>
    p ≠ 0#64 ∧ VkabJetSectorInRange s ∧
    (cell64 p (BitVec.ofInt 64 s.tx) ⋆
     cell64 (p + 8#64) (BitVec.ofInt 64 s.ty) ⋆
     array64 (p + 16#64) (s.jetC.map (BitVec.ofInt 64)) ⋆
     array (t := i32) (p + 80#64)
       [ BitVec.ofNat 32 s.jetOrd, BitVec.ofNat 32 s.surfId, BitVec.ofNat 32 s.sideFlag,
         BitVec.ofNat 32 s.cellBelow, BitVec.ofNat 32 s.cellAbove, BitVec.ofNat 32 s.faceId,
         BitVec.ofNat 32 s.orientBit, s.flags ] ⋆
     cell64 (p + 112#64) (BitVec.ofNat 64 s.branchId) ⋆
     cell64 (p + 120#64) (BitVec.ofNat 64 s.pad)) m

/-- Owned mutable contiguous array of 128-byte `BrepAtotalJetSector`s. -/
@[expose] public def VkabJetSectorArrayAt (base : BitVec 64) :
    List AtotalJetSectorModel → Mem 64 → Prop
  | [] => emp
  | s :: rest => VkabJetSectorAt base s ⋆ VkabJetSectorArrayAt (base + 128#64) rest

/-- Read-only 64-byte `BrepVkabCellWitness` at `p`. -/
@[expose] public def VkabCellWitnessRoAt (p : BitVec 64) (w : VkabCellWitnessModel)
    (m : Mem 64) : Prop :=
  p + 24#64 ≠ 0#64 ∧ w.cellId < 2 ^ 64 ∧ w.isUnbounded < 2 ^ 64 ∧ w.compId < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 w.cellId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 w.isUnbounded) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 w.compId) ∧
  VkabPt3RoAt (p + 24#64) w.wit m

/-- Read-only 64-byte `BrepVkabPatchIn` at `p`. -/
@[expose] public def VkabPatchInRoAt (p : BitVec 64) (pa : VkabPatchInModel) (m : Mem 64) : Prop :=
  pa.faceId < 2 ^ 64 ∧ pa.surfId < 2 ^ 64 ∧ pa.cellPos < 2 ^ 64 ∧ pa.cellNeg < 2 ^ 64 ∧
  pa.origShell < 2 ^ 64 ∧ pa.uvLoopId < 2 ^ 64 ∧ vkabInI64 pa.coincSense ∧ pa.coincOwner < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 pa.faceId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 pa.surfId) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 pa.cellPos) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 pa.cellNeg) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 pa.origShell) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 pa.uvLoopId) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 pa.coincSense) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 pa.coincOwner)

/-- Owned 64-byte `BrepQcsgCell` at `p`. -/
@[expose] public def VkabQcsgCellAt (p : BitVec 64) (c : QcsgCellModel) : Mem 64 → Prop :=
  fun m =>
    c.cellId < 2 ^ 64 ∧ c.inA < 2 ^ 64 ∧ c.inB < 2 ^ 64 ∧ c.kept < 2 ^ 64 ∧
    c.isUnbounded < 2 ^ 64 ∧ c.compId < 2 ^ 64 ∧ c.flags < 2 ^ 64 ∧ c.pad < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 c.cellId, BitVec.ofNat 64 c.inA, BitVec.ofNat 64 c.inB,
        BitVec.ofNat 64 c.kept, BitVec.ofNat 64 c.isUnbounded, BitVec.ofNat 64 c.compId,
        BitVec.ofNat 64 c.flags, BitVec.ofNat 64 c.pad ] m

/-- Owned array of 64-byte `BrepQcsgCell`s. -/
@[expose] public def VkabQcsgCellArrayAt (base : BitVec 64) : List QcsgCellModel → Mem 64 → Prop
  | [] => emp
  | c :: rest => VkabQcsgCellAt base c ⋆ VkabQcsgCellArrayAt (base + 64#64) rest

/-- Writable uninitialized `n` 64-byte 8-word slots starting at `base`. -/
@[expose] public def VkabWord64Slots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => (fun m => ∃ w : BitVec 64, cell64 base w m) ⋆ VkabWord64Slots (base + 8#64) n

/-- Owned 64-byte `BrepQcsgFacePatch` at `p`. -/
@[expose] public def VkabQcsgPatchAt (p : BitVec 64) (f : QcsgFacePatchModel) : Mem 64 → Prop :=
  fun m =>
    f.faceId < 2 ^ 64 ∧ f.surfId < 2 ^ 64 ∧ f.cellPos < 2 ^ 64 ∧ f.cellNeg < 2 ^ 64 ∧
    f.origShell < 2 ^ 64 ∧ f.uvLoopId < 2 ^ 64 ∧ f.onBoundary < 2 ^ 64 ∧ vkabInI64 f.outOrient ∧
    array64 p
      [ BitVec.ofNat 64 f.faceId, BitVec.ofNat 64 f.surfId, BitVec.ofNat 64 f.cellPos,
        BitVec.ofNat 64 f.cellNeg, BitVec.ofNat 64 f.origShell, BitVec.ofNat 64 f.uvLoopId,
        BitVec.ofNat 64 f.onBoundary, BitVec.ofInt 64 f.outOrient ] m

/-- Owned array of 64-byte `BrepQcsgFacePatch`s. -/
@[expose] public def VkabQcsgPatchArrayAt (base : BitVec 64) :
    List QcsgFacePatchModel → Mem 64 → Prop
  | [] => emp
  | f :: rest => VkabQcsgPatchAt base f ⋆ VkabQcsgPatchArrayAt (base + 64#64) rest

/-- Owned 64-byte `BrepQcsgOutFace` at `p`. -/
@[expose] public def VkabQcsgOutFaceAt (p : BitVec 64) (f : QcsgOutFaceModel) : Mem 64 → Prop :=
  fun m =>
    f.outIdx < 2 ^ 64 ∧ f.srcFaceId < 2 ^ 64 ∧ f.surfId < 2 ^ 64 ∧ f.origShell < 2 ^ 64 ∧
    f.cellIn < 2 ^ 64 ∧ f.cellOut < 2 ^ 64 ∧ vkabInI64 f.orient ∧ f.uvLoopId < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 f.outIdx, BitVec.ofNat 64 f.srcFaceId, BitVec.ofNat 64 f.surfId,
        BitVec.ofNat 64 f.origShell, BitVec.ofNat 64 f.cellIn, BitVec.ofNat 64 f.cellOut,
        BitVec.ofInt 64 f.orient, BitVec.ofNat 64 f.uvLoopId ] m

/-- Owned array of 64-byte `BrepQcsgOutFace`s. -/
@[expose] public def VkabQcsgOutFaceArrayAt (base : BitVec 64) :
    List QcsgOutFaceModel → Mem 64 → Prop
  | [] => emp
  | f :: rest => VkabQcsgOutFaceAt base f ⋆ VkabQcsgOutFaceArrayAt (base + 64#64) rest

/-- Read-only 32-byte `BrepAtotalBaseCell2D` at `p`. -/
@[expose] public def VkabAtotalBaseRoAt (p : BitVec 64) (b : AtotalBaseCell2DModel)
    (m : Mem 64) : Prop :=
  b.baseId < 2 ^ 32 ∧ b.dim2 < 2 ^ 32 ∧ b.stackFirst < 2 ^ 32 ∧ b.stackLen < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 b.baseId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 b.dim2) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 b.stackFirst) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 b.stackLen)

/-- Read-only 64-byte `BrepAtotalCadCell3` at `p`. -/
@[expose] public def VkabAtotalCell3RoAt (p : BitVec 64) (c : AtotalCadCell3Model)
    (m : Mem 64) : Prop :=
  c.cellId < 2 ^ 32 ∧ c.baseId < 2 ^ 32 ∧ c.stackPos < 2 ^ 32 ∧ c.isSection < 2 ^ 32 ∧
  c.inA < 2 ^ 32 ∧ c.inB < 2 ^ 32 ∧ c.keep3d < 2 ^ 32 ∧ c.inClosure < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 c.cellId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 c.baseId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 c.stackPos) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 c.isSection) ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 c.inA) ∧
  loadVal m i32 (p + 28#64) = some (BitVec.ofNat 32 c.inB) ∧
  loadVal m i32 (p + 52#64) = some (BitVec.ofNat 32 c.keep3d) ∧
  loadVal m i32 (p + 56#64) = some (BitVec.ofNat 32 c.inClosure) ∧
  loadVal m i32 (p + 60#64) = some c.flags

/-- Owned mutable 64-byte `BrepAtotalCadCell3` slot (`16` `u32` words) at `p`. -/
@[expose] public def VkabAtotalCell3Slot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 32), ws.length = 16 ∧ array (t := i32) p ws m

/-- Owned 64-byte `BrepAtotalCadCell3` output record at `p` pinning all 9 regularized fields. -/
@[expose] public def VkabAtotalCell3OutAt (p : BitVec 64) (c : AtotalCadCell3Model) :
    Mem 64 → Prop :=
  fun m =>
    c.cellId < 2 ^ 32 ∧ c.baseId < 2 ^ 32 ∧ c.stackPos < 2 ^ 32 ∧
    c.isSection < 2 ^ 32 ∧ c.inA < 2 ^ 32 ∧ c.inB < 2 ^ 32 ∧
    c.keep3d < 2 ^ 32 ∧ c.inClosure < 2 ^ 32 ∧
    ∃ ws : List (BitVec 32), ws.length = 16 ∧ array (t := i32) p ws m ∧
      ws[0]? = some (BitVec.ofNat 32 c.cellId) ∧
      ws[1]? = some (BitVec.ofNat 32 c.baseId) ∧
      ws[2]? = some (BitVec.ofNat 32 c.stackPos) ∧
      ws[3]? = some (BitVec.ofNat 32 c.isSection) ∧
      ws[6]? = some (BitVec.ofNat 32 c.inA) ∧
      ws[7]? = some (BitVec.ofNat 32 c.inB) ∧
      ws[13]? = some (BitVec.ofNat 32 c.keep3d) ∧
      ws[14]? = some (BitVec.ofNat 32 c.inClosure) ∧
      ws[15]? = some c.flags

/-- Owned contiguous array of 64-byte `BrepAtotalCadCell3` output records. -/
@[expose] public def VkabAtotalCell3OutArrayAt (base : BitVec 64) :
    List AtotalCadCell3Model → Mem 64 → Prop
  | [] => emp
  | c :: rest => VkabAtotalCell3OutAt base c ⋆ VkabAtotalCell3OutArrayAt (base + 64#64) rest

/-- Owned mutable array of `n` `BrepAtotalCadCell3` slots. -/
@[expose] public def VkabAtotalCell3Slots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkabAtotalCell3Slot base ⋆ VkabAtotalCell3Slots (base + 64#64) n

/-- Read-only 32-byte `BrepAtotalCadAdj` at `p`. -/
@[expose] public def VkabAtotalAdjRoAt (p : BitVec 64) (a : AtotalCadAdjModel)
    (m : Mem 64) : Prop :=
  a.lowCell < 2 ^ 32 ∧ a.openCell < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 a.lowCell) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 a.openCell)

/-- Read-only 32-byte `BrepAtotalSheet` at `p`. -/
@[expose] public def VkabAtotalSheetRoAt (p : BitVec 64) (sh : AtotalSheetModel)
    (m : Mem 64) : Prop :=
  sh.sheetId < 2 ^ 32 ∧ sh.surfId < 2 ^ 32 ∧ sh.cellBelow < 2 ^ 32 ∧
  sh.cellAbove < 2 ^ 32 ∧ sh.uvLoopId < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 sh.sheetId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 sh.surfId) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 sh.cellBelow) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 sh.cellAbove) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 sh.uvLoopId)

/-- Read-only 32-byte `BrepAtotalBranch` at `p`. -/
@[expose] public def VkabAtotalBranchRoAt (p : BitVec 64) (br : AtotalBranchModel)
    (m : Mem 64) : Prop :=
  br.branchId < 2 ^ 32 ∧ br.sectorFirst < 2 ^ 32 ∧ br.sectorDeg < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 br.branchId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 br.sectorFirst) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 br.sectorDeg)

/-- Owned 32-byte `BrepAtotalBndFace` at `p`. -/
@[expose] public def VkabAtotalBndFaceAt (p : BitVec 64) (f : AtotalBndFaceModel) :
    Mem 64 → Prop :=
  fun m =>
    f.outId < 2 ^ 32 ∧ f.sheetId < 2 ^ 32 ∧ f.surfId < 2 ^ 32 ∧
    f.cellIn < 2 ^ 32 ∧ f.cellOut < 2 ^ 32 ∧ vkabInI32 f.orient ∧ f.uvLoopId < 2 ^ 32 ∧
    array (t := i32) p
      [ BitVec.ofNat 32 f.outId, BitVec.ofNat 32 f.sheetId, BitVec.ofNat 32 f.surfId,
        BitVec.ofNat 32 f.cellIn, BitVec.ofNat 32 f.cellOut, BitVec.ofInt 32 f.orient,
        BitVec.ofNat 32 f.uvLoopId, f.flags ] m

/-- Owned contiguous array of 32-byte `BrepAtotalBndFace` records. -/
@[expose] public def VkabAtotalBndFaceArrayAt (base : BitVec 64) :
    List AtotalBndFaceModel → Mem 64 → Prop
  | [] => emp
  | f :: rest => VkabAtotalBndFaceAt base f ⋆ VkabAtotalBndFaceArrayAt (base + 32#64) rest

/-- Owned 32-byte `BrepAtotalPinchTwin` at `p`. -/
@[expose] public def VkabAtotalPinchTwinAt (p : BitVec 64) (t : AtotalPinchTwinModel) :
    Mem 64 → Prop :=
  fun m =>
    t.branchId < 2 ^ 32 ∧ t.slotIdx < 2 ^ 32 ∧ t.sectorIdx < 2 ^ 32 ∧ t.faceId < 2 ^ 32 ∧
    t.twinSlot < 2 ^ 32 ∧ t.twinSec < 2 ^ 32 ∧ t.shellPair < 2 ^ 32 ∧ vkabInI32 t.orient ∧
    array (t := i32) p
      [ BitVec.ofNat 32 t.branchId, BitVec.ofNat 32 t.slotIdx, BitVec.ofNat 32 t.sectorIdx,
        BitVec.ofNat 32 t.faceId, BitVec.ofNat 32 t.twinSlot, BitVec.ofNat 32 t.twinSec,
        BitVec.ofNat 32 t.shellPair, BitVec.ofInt 32 t.orient ] m

/-- Owned contiguous array of 32-byte `BrepAtotalPinchTwin` records. -/
@[expose] public def VkabAtotalPinchTwinArrayAt (base : BitVec 64) :
    List AtotalPinchTwinModel → Mem 64 → Prop
  | [] => emp
  | t :: rest => VkabAtotalPinchTwinAt base t ⋆ VkabAtotalPinchTwinArrayAt (base + 32#64) rest

/-- Owned array of `n` uninitialized 32-byte `8 × u32` slots. -/
@[expose] public def VkabU32x8Slots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 =>
    (fun m => ∃ ws : List (BitVec 32), ws.length = 8 ∧ array (t := i32) base ws m) ⋆
    VkabU32x8Slots (base + 32#64) n

/-- Read-only 32-byte `BrepAtotalVertStar` at `p`. -/
@[expose] public def VkabAtotalVertStarRoAt (p : BitVec 64) (v : AtotalVertStarModel)
    (m : Mem 64) : Prop :=
  v.vertId < 2 ^ 32 ∧ v.surfValence < 2 ^ 32 ∧ v.incFirst < 2 ^ 32 ∧ v.incCount < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 v.vertId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 v.surfValence) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 v.incFirst) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 v.incCount)

/-- Read-only 32-byte `BrepAtotalVertIncid` at `p`. -/
@[expose] public def VkabAtotalVertIncidRoAt (p : BitVec 64) (inc : AtotalVertIncidModel)
    (m : Mem 64) : Prop :=
  inc.vertId < 2 ^ 32 ∧ inc.branchId < 2 ^ 32 ∧ inc.sheetId < 2 ^ 32 ∧
  inc.dirIn < 2 ^ 32 ∧ inc.pairIdx < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 inc.vertId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 inc.branchId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 inc.sheetId) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 inc.dirIn) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 inc.pairIdx)

/-- Read-only 48-byte `BrepVkabStarView` + arrays at `p`. -/
@[expose] public def VkabStarViewRoAt (p : BitVec 64) (verts : List AtotalVertStarModel)
    (incids : List AtotalVertIncidModel) (nBranches : Nat) (m : Mem 64) : Prop :=
  ∃ vPtr iPtr : BitVec 64,
    verts.length < 2 ^ 58 ∧ incids.length < 2 ^ 58 ∧ nBranches < 2 ^ 64 ∧
    (0 < verts.length → vPtr ≠ 0#64) ∧ (0 < incids.length → iPtr ≠ 0#64) ∧
    loadVal m i64 p = some vPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 verts.length) ∧
    loadVal m i64 (p + 16#64) = some iPtr ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 incids.length) ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 nBranches) ∧
    (∀ (i : Nat) (hi : i < verts.length),
      VkabAtotalVertStarRoAt (vPtr + BitVec.ofNat 64 (32 * i)) (verts[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < incids.length),
      VkabAtotalVertIncidRoAt (iPtr + BitVec.ofNat 64 (32 * i)) (incids[i]'hi) m)

/-! ## 3. Memory Layout Predicates (Layer 3: TopoName, `VkAnalyticShell`, & `StepExportV3`) -/

/-- Read-only 48-byte `BrepVkabTopoName` at `p`. -/
@[expose] public def VkabTopoNameRoAt (p : BitVec 64) (tn : VkabTopoNameModel)
    (m : Mem 64) : Prop :=
  tn.srcSolid < 2 ^ 64 ∧ tn.srcFace < 2 ^ 64 ∧ tn.ssiPartner < 2 ^ 64 ∧
  tn.branchId < 2 ^ 64 ∧ tn.patchId < 2 ^ 64 ∧ tn.orientBit < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 tn.srcSolid) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 tn.srcFace) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 tn.ssiPartner) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 tn.branchId) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 tn.patchId) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 tn.orientBit)

/-- Owned 48-byte `BrepVkabTopoName` at `p`. -/
@[expose] public def VkabTopoNameAt (p : BitVec 64) (tn : VkabTopoNameModel) : Mem 64 → Prop :=
  fun m =>
    tn.srcSolid < 2 ^ 64 ∧ tn.srcFace < 2 ^ 64 ∧ tn.ssiPartner < 2 ^ 64 ∧
    tn.branchId < 2 ^ 64 ∧ tn.patchId < 2 ^ 64 ∧ tn.orientBit < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 tn.srcSolid, BitVec.ofNat 64 tn.srcFace, BitVec.ofNat 64 tn.ssiPartner,
        BitVec.ofNat 64 tn.branchId, BitVec.ofNat 64 tn.patchId, BitVec.ofNat 64 tn.orientBit ] m

/-- Owned contiguous array of 48-byte `BrepVkabTopoName`s. -/
@[expose] public def VkabTopoNameArrayAt (base : BitVec 64) :
    List VkabTopoNameModel → Mem 64 → Prop
  | [] => emp
  | tn :: rest => VkabTopoNameAt base tn ⋆ VkabTopoNameArrayAt (base + 48#64) rest

/-- Writable `n` uninitialized 48-byte `BrepVkabTopoName` slots. -/
@[expose] public def VkabTopoNameSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 =>
    (fun m => ∃ ws : List (BitVec 64), ws.length = 6 ∧ array64 base ws m) ⋆
    VkabTopoNameSlots (base + 48#64) n

/-- Read-only 32-byte `BrepVkabLineageIn` + backing arrays at `p`. -/
@[expose] public def VkabLineageInRoAt (p : BitVec 64) (srcs : List VkabTopoNameModel)
    (isVoids : List Nat) (m : Mem 64) : Prop :=
  ∃ sPtr vPtr : BitVec 64,
    srcs.length < 2 ^ 57 ∧ isVoids.length = srcs.length ∧
    (0 < srcs.length → sPtr ≠ 0#64 ∧ vPtr ≠ 0#64) ∧
    loadVal m i64 p = some sPtr ∧
    loadVal m i64 (p + 8#64) = some vPtr ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 srcs.length) ∧
    (∀ (i : Nat) (hi : i < srcs.length),
      VkabTopoNameRoAt (sPtr + BitVec.ofNat 64 (48 * i)) (srcs[i]'hi) m ∧
      isVoids.getD i 0 < 2 ^ 64 ∧
      loadVal m i64 (vPtr + BitVec.ofNat 64 (8 * i)) = some (BitVec.ofNat 64 (isVoids.getD i 0)))

/-- Read-only 112-byte `BrepVkabShellHdr` at `p`. -/
@[expose] public def VkabShellHdrRoAt (p : BitVec 64) (h : VkabShellHdrModel)
    (m : Mem 64) : Prop :=
  h.nVerts < 2 ^ 64 ∧ h.nSurfs < 2 ^ 64 ∧ h.nCtrlPts < 2 ^ 64 ∧ h.nKnots < 2 ^ 64 ∧
  h.nPcurvePts < 2 ^ 64 ∧ h.nPcurves < 2 ^ 64 ∧ h.nEdges < 2 ^ 64 ∧ h.nHes < 2 ^ 64 ∧
  h.nLoops < 2 ^ 64 ∧ h.nFaces < 2 ^ 64 ∧ h.nShells < 2 ^ 64 ∧ h.nSolids < 2 ^ 64 ∧
  h.coordScale < 2 ^ 64 ∧ h.flags < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 h.nVerts) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 h.nSurfs) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 h.nCtrlPts) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 h.nKnots) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 h.nPcurvePts) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 h.nPcurves) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 h.nEdges) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 h.nHes) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofNat 64 h.nLoops) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofNat 64 h.nFaces) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofNat 64 h.nShells) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofNat 64 h.nSolids) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofNat 64 h.coordScale) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofNat 64 h.flags)

/-- Read-only 32-byte `BrepVkabStepVert` at `p`. -/
@[expose] public def VkabStepVertRoAt (p : BitVec 64) (v : VkabStepVertModel)
    (m : Mem 64) : Prop :=
  v.geomVertId < 2 ^ 64 ∧ vkabInI64 v.pt.xS ∧ vkabInI64 v.pt.yS ∧ vkabInI64 v.pt.zS ∧
  loadVal m i64 p = some (BitVec.ofNat 64 v.geomVertId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 v.pt.xS) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 v.pt.yS) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 v.pt.zS)

/-- Read-only 32-byte `BrepVkabStepCtrlPt` at `p`. -/
@[expose] public def VkabStepCtrlPtRoAt (p : BitVec 64) (c : VkabStepCtrlPtModel)
    (m : Mem 64) : Prop :=
  vkabInI64 c.pt.xS ∧ vkabInI64 c.pt.yS ∧ vkabInI64 c.pt.zS ∧ c.wS < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 c.pt.xS) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 c.pt.yS) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 c.pt.zS) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 c.wS)

/-- Read-only 16-byte `BrepVkabStepKnot` at `p`. -/
@[expose] public def VkabStepKnotRoAt (p : BitVec 64) (k : VkabStepKnotModel)
    (m : Mem 64) : Prop :=
  vkabInI64 k.uS ∧ k.mult < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 k.uS) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 k.mult)

/-- Read-only 16-byte `BrepVkabStepPt2` at `p`. -/
@[expose] public def VkabStepPt2RoAt (p : BitVec 64) (pt : VkabStepPt2Model) (m : Mem 64) : Prop :=
  vkabInI64 pt.uS ∧ vkabInI64 pt.vS ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pt.uS) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pt.vS)

/-- Read-only 32-byte `BrepVkabStepPcurve` at `p`. -/
@[expose] public def VkabStepPcurveRoAt (p : BitVec 64) (pc : VkabStepPcurveModel)
    (m : Mem 64) : Prop :=
  pc.faceId < 2 ^ 32 ∧ pc.deg < 2 ^ 32 ∧ pc.ptStart < 2 ^ 32 ∧ pc.ptCnt < 2 ^ 32 ∧
  pc.knotStart < 2 ^ 32 ∧ pc.knotCnt < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 pc.faceId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 pc.deg) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 pc.ptStart) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 pc.ptCnt) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 pc.knotStart) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 pc.knotCnt)

/-- Read-only 144-byte `BrepVkabStepEdge` at `p`. -/
@[expose] public def VkabStepEdgeRoAt (p : BitVec 64) (e : VkabStepEdgeModel)
    (m : Mem 64) : Prop :=
  e.geomEdgeId < 2 ^ 32 ∧ e.curveKind < 2 ^ 32 ∧ e.vStart < 2 ^ 32 ∧ e.vEnd < 2 ^ 32 ∧
  e.hePos < 2 ^ 32 ∧ e.heNeg < 2 ^ 32 ∧ e.bsDeg < 2 ^ 32 ∧ e.bsCtrlSt < 2 ^ 32 ∧
  e.bsCtrlCnt < 2 ^ 32 ∧ e.bsKnotSt < 2 ^ 32 ∧ e.bsKnotCnt < 2 ^ 32 ∧
  e.pcStart < 2 ^ 32 ∧ e.pcCnt < 2 ^ 32 ∧ e.param0S < 2 ^ 64 ∧ e.param1S < 2 ^ 64 ∧
  vkabInI64 e.frame.orig.xS ∧ vkabInI64 e.frame.orig.yS ∧ vkabInI64 e.frame.orig.zS ∧
  vkabInI64 e.frame.ax.xS ∧ vkabInI64 e.frame.ax.yS ∧ vkabInI64 e.frame.ax.zS ∧
  vkabInI64 e.frame.refDir.xS ∧ vkabInI64 e.frame.refDir.yS ∧ vkabInI64 e.frame.refDir.zS ∧
  loadVal m i32 p = some (BitVec.ofNat 32 e.geomEdgeId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 e.curveKind) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 e.vStart) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 e.vEnd) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 e.hePos) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 e.heNeg) ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 e.bsDeg) ∧
  loadVal m i32 (p + 28#64) = some (BitVec.ofNat 32 e.bsCtrlSt) ∧
  loadVal m i32 (p + 32#64) = some (BitVec.ofNat 32 e.bsCtrlCnt) ∧
  loadVal m i32 (p + 36#64) = some (BitVec.ofNat 32 e.bsKnotSt) ∧
  loadVal m i32 (p + 40#64) = some (BitVec.ofNat 32 e.bsKnotCnt) ∧
  loadVal m i32 (p + 44#64) = some (BitVec.ofNat 32 e.pcStart) ∧
  loadVal m i32 (p + 48#64) = some (BitVec.ofNat 32 e.pcCnt) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 e.frame.orig.xS) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 e.frame.orig.yS) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 e.frame.orig.zS) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 e.frame.ax.xS) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 e.frame.ax.yS) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 e.frame.ax.zS) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 e.frame.refDir.xS) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 e.frame.refDir.yS) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 e.frame.refDir.zS) ∧
  loadVal m i64 (p + 128#64) = some (BitVec.ofNat 64 e.param0S) ∧
  loadVal m i64 (p + 136#64) = some (BitVec.ofNat 64 e.param1S)

/-- Read-only 32-byte `BrepVkabStepHe` at `p`. -/
@[expose] public def VkabStepHeRoAt (p : BitVec 64) (he : VkabStepHeModel) (m : Mem 64) : Prop :=
  he.geomEdgeId < 2 ^ 32 ∧ he.sense < 2 ^ 32 ∧ he.loopId < 2 ^ 32 ∧ he.twin < 2 ^ 32 ∧
  he.next < 2 ^ 32 ∧ he.prev < 2 ^ 32 ∧ he.shellId < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 he.geomEdgeId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 he.sense) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 he.loopId) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 he.twin) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 he.next) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 he.prev) ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 he.shellId)

/-- Read-only 16-byte `BrepVkabStepLoop` at `p`. -/
@[expose] public def VkabStepLoopRoAt (p : BitVec 64) (lp : VkabStepLoopModel)
    (m : Mem 64) : Prop :=
  lp.heStart < 2 ^ 32 ∧ lp.heCnt < 2 ^ 32 ∧ lp.isOuter < 2 ^ 32 ∧ lp.faceId < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 lp.heStart) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 lp.heCnt) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 lp.isOuter) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 lp.faceId)

/-- Read-only 64-byte `BrepVkabFace` at `p`. -/
@[expose] public def VkabFaceRoAt (p : BitVec 64) (fc : VkabFaceModel) (m : Mem 64) : Prop :=
  fc.faceId < 2 ^ 64 ∧ fc.shellId < 2 ^ 64 ∧ fc.surfId < 2 ^ 64 ∧ fc.orient < 2 ^ 64 ∧
  fc.loopStart < 2 ^ 64 ∧ fc.loopCnt < 2 ^ 64 ∧ fc.coneROrigS < 2 ^ 64 ∧ fc.coneSemiS < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 fc.faceId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 fc.shellId) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 fc.surfId) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 fc.orient) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 fc.loopStart) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 fc.loopCnt) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 fc.coneROrigS) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 fc.coneSemiS)

/-- Read-only 32-byte `BrepVkabStepShell` at `p`. -/
@[expose] public def VkabStepShellRoAt (p : BitVec 64) (sh : VkabStepShellModel)
    (m : Mem 64) : Prop :=
  sh.shellId < 2 ^ 32 ∧ sh.solidId < 2 ^ 32 ∧ sh.isVoid < 2 ^ 32 ∧
  sh.faceStart < 2 ^ 32 ∧ sh.faceCnt < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 sh.shellId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 sh.solidId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 sh.isVoid) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 sh.faceStart) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 sh.faceCnt)

/-- Read-only 16-byte `BrepVkabStepSolid` at `p`. -/
@[expose] public def VkabStepSolidRoAt (p : BitVec 64) (so : VkabStepSolidModel)
    (m : Mem 64) : Prop :=
  so.solidId < 2 ^ 32 ∧ so.shellStart < 2 ^ 32 ∧ so.shellCnt < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 so.solidId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 so.shellStart) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 so.shellCnt)

/-- Capacities record for `BrepVkabShellBufs`. -/
public structure VkabShellCaps where
  vertsCap    : Nat
  surfsCap    : Nat
  ctrlCap     : Nat
  knotsCap    : Nat
  pcurvePtCap : Nat
  pcurvesCap  : Nat
  edgesCap    : Nat
  hesCap      : Nat
  loopsCap    : Nat
  facesCap    : Nat
  shellsCap   : Nat
  solidsCap   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Capacity sufficiency predicate for `VkabShellHdrModel` against `VkabShellCaps` (12 bufs). -/
@[expose] public def VkabShellCapsFit (h : VkabShellHdrModel) (c : VkabShellCaps) : Prop :=
  h.nVerts ≤ c.vertsCap ∧ h.nSurfs ≤ c.surfsCap ∧ h.nCtrlPts ≤ c.ctrlCap ∧
  h.nKnots ≤ c.knotsCap ∧ h.nPcurvePts ≤ c.pcurvePtCap ∧ h.nPcurves ≤ c.pcurvesCap ∧
  h.nEdges ≤ c.edgesCap ∧ h.nHes ≤ c.hesCap ∧ h.nLoops ≤ c.loopsCap ∧
  h.nFaces ≤ c.facesCap ∧ h.nShells ≤ c.shellsCap ∧ h.nSolids ≤ c.solidsCap

/-- Capacity sufficiency predicate for `BrepVkabStepV3Bufs` (11 output bufs, no `surfs` array). -/
@[expose] public def VkabStepV3BufCapsFit (h : VkabShellHdrModel) (c : VkabShellCaps) : Prop :=
  h.nVerts ≤ c.vertsCap ∧ h.nCtrlPts ≤ c.ctrlCap ∧ h.nKnots ≤ c.knotsCap ∧
  h.nPcurvePts ≤ c.pcurvePtCap ∧ h.nPcurves ≤ c.pcurvesCap ∧ h.nEdges ≤ c.edgesCap ∧
  h.nHes ≤ c.hesCap ∧ h.nLoops ≤ c.loopsCap ∧ h.nFaces ≤ c.facesCap ∧
  h.nShells ≤ c.shellsCap ∧ h.nSolids ≤ c.solidsCap

/-- Read-only 192-byte `BrepVkabShellBufs` header + backing arrays at `p`. -/
@[expose] public def VkabShellBufsRoAt (p : BitVec 64) (sh : VkabShellModel)
    (caps : VkabShellCaps) (m : Mem 64) : Prop :=
  ∃ vp sp cp kp p2p pcp ep hp lp fp shp sop : BitVec 64,
    vp ≠ 0#64 ∧ sp ≠ 0#64 ∧ ep ≠ 0#64 ∧ hp ≠ 0#64 ∧
    lp ≠ 0#64 ∧ fp ≠ 0#64 ∧ shp ≠ 0#64 ∧ sop ≠ 0#64 ∧
    (0 < sh.ctrlPts.length → cp ≠ 0#64) ∧ (0 < sh.knots.length → kp ≠ 0#64) ∧
    (0 < sh.pcurvePts.length → p2p ≠ 0#64) ∧ (0 < sh.pcurves.length → pcp ≠ 0#64) ∧
    caps.vertsCap < 2 ^ 64 ∧ caps.surfsCap < 2 ^ 64 ∧ caps.ctrlCap < 2 ^ 64 ∧
    caps.knotsCap < 2 ^ 64 ∧ caps.pcurvePtCap < 2 ^ 64 ∧ caps.pcurvesCap < 2 ^ 64 ∧
    caps.edgesCap < 2 ^ 64 ∧ caps.hesCap < 2 ^ 64 ∧ caps.loopsCap < 2 ^ 64 ∧
    caps.facesCap < 2 ^ 64 ∧ caps.shellsCap < 2 ^ 64 ∧ caps.solidsCap < 2 ^ 64 ∧
    loadVal m i64 p = some vp ∧ loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 caps.vertsCap) ∧
    loadVal m i64 (p + 16#64) = some sp ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 caps.surfsCap) ∧
    loadVal m i64 (p + 32#64) = some cp ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 caps.ctrlCap) ∧
    loadVal m i64 (p + 48#64) = some kp ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 caps.knotsCap) ∧
    loadVal m i64 (p + 64#64) = some p2p ∧
    loadVal m i64 (p + 72#64) = some (BitVec.ofNat 64 caps.pcurvePtCap) ∧
    loadVal m i64 (p + 80#64) = some pcp ∧
    loadVal m i64 (p + 88#64) = some (BitVec.ofNat 64 caps.pcurvesCap) ∧
    loadVal m i64 (p + 96#64) = some ep ∧
    loadVal m i64 (p + 104#64) = some (BitVec.ofNat 64 caps.edgesCap) ∧
    loadVal m i64 (p + 112#64) = some hp ∧
    loadVal m i64 (p + 120#64) = some (BitVec.ofNat 64 caps.hesCap) ∧
    loadVal m i64 (p + 128#64) = some lp ∧
    loadVal m i64 (p + 136#64) = some (BitVec.ofNat 64 caps.loopsCap) ∧
    loadVal m i64 (p + 144#64) = some fp ∧
    loadVal m i64 (p + 152#64) = some (BitVec.ofNat 64 caps.facesCap) ∧
    loadVal m i64 (p + 160#64) = some shp ∧
    loadVal m i64 (p + 168#64) = some (BitVec.ofNat 64 caps.shellsCap) ∧
    loadVal m i64 (p + 176#64) = some sop ∧
    loadVal m i64 (p + 184#64) = some (BitVec.ofNat 64 caps.solidsCap) ∧
    (VkabShellCapsFit sh.hdr caps →
      sh.verts.length = sh.hdr.nVerts ∧ sh.surfs.length = sh.hdr.nSurfs ∧
      sh.ctrlPts.length = sh.hdr.nCtrlPts ∧ sh.knots.length = sh.hdr.nKnots ∧
      sh.pcurvePts.length = sh.hdr.nPcurvePts ∧ sh.pcurves.length = sh.hdr.nPcurves ∧
      sh.edges.length = sh.hdr.nEdges ∧ sh.hes.length = sh.hdr.nHes ∧
      sh.loops.length = sh.hdr.nLoops ∧ sh.faces.length = sh.hdr.nFaces ∧
      sh.shells.length = sh.hdr.nShells ∧ sh.solids.length = sh.hdr.nSolids) ∧
    (∀ (i : Nat) (hi : i < sh.verts.length),
      VkabStepVertRoAt (vp + BitVec.ofNat 64 (32 * i)) (sh.verts[i]'hi) m) ∧
    VkabSurfRoArrayAt sp sh.surfs m ∧
    (∀ (i : Nat) (hi : i < sh.ctrlPts.length),
      VkabStepCtrlPtRoAt (cp + BitVec.ofNat 64 (32 * i)) (sh.ctrlPts[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.knots.length),
      VkabStepKnotRoAt (kp + BitVec.ofNat 64 (16 * i)) (sh.knots[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.pcurvePts.length),
      VkabStepPt2RoAt (p2p + BitVec.ofNat 64 (16 * i)) (sh.pcurvePts[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.pcurves.length),
      VkabStepPcurveRoAt (pcp + BitVec.ofNat 64 (32 * i)) (sh.pcurves[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.edges.length),
      VkabStepEdgeRoAt (ep + BitVec.ofNat 64 (144 * i)) (sh.edges[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.hes.length),
      VkabStepHeRoAt (hp + BitVec.ofNat 64 (32 * i)) (sh.hes[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.loops.length),
      VkabStepLoopRoAt (lp + BitVec.ofNat 64 (16 * i)) (sh.loops[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.faces.length),
      VkabFaceRoAt (fp + BitVec.ofNat 64 (64 * i)) (sh.faces[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.shells.length),
      VkabStepShellRoAt (shp + BitVec.ofNat 64 (32 * i)) (sh.shells[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.solids.length),
      VkabStepSolidRoAt (sop + BitVec.ofNat 64 (16 * i)) (sh.solids[i]'hi) m)

/-- Owned 32-byte `BrepVkabStepVert` at `p`. -/
@[expose] public def VkabStepVertAt (p : BitVec 64) (v : VkabStepVertModel) : Mem 64 → Prop :=
  fun m =>
    v.geomVertId < 2 ^ 64 ∧ vkabInI64 v.pt.xS ∧ vkabInI64 v.pt.yS ∧ vkabInI64 v.pt.zS ∧
    array64 p [BitVec.ofNat 64 v.geomVertId, BitVec.ofInt 64 v.pt.xS,
               BitVec.ofInt 64 v.pt.yS, BitVec.ofInt 64 v.pt.zS] m

/-- Owned contiguous array of 32-byte `BrepVkabStepVert` records. -/
@[expose] public def VkabStepVertArrayAt (base : BitVec 64) :
    List VkabStepVertModel → Mem 64 → Prop
  | [] => emp
  | v :: rest => VkabStepVertAt base v ⋆ VkabStepVertArrayAt (base + 32#64) rest

/-- Owned 32-byte `BrepVkabStepCtrlPt` at `p`. -/
@[expose] public def VkabStepCtrlPtAt (p : BitVec 64) (c : VkabStepCtrlPtModel) : Mem 64 → Prop :=
  fun m =>
    vkabInI64 c.pt.xS ∧ vkabInI64 c.pt.yS ∧ vkabInI64 c.pt.zS ∧ c.wS < 2 ^ 64 ∧
    array64 p [BitVec.ofInt 64 c.pt.xS, BitVec.ofInt 64 c.pt.yS,
               BitVec.ofInt 64 c.pt.zS, BitVec.ofNat 64 c.wS] m

/-- Owned contiguous array of 32-byte `BrepVkabStepCtrlPt` records. -/
@[expose] public def VkabStepCtrlPtArrayAt (base : BitVec 64) :
    List VkabStepCtrlPtModel → Mem 64 → Prop
  | [] => emp
  | c :: rest => VkabStepCtrlPtAt base c ⋆ VkabStepCtrlPtArrayAt (base + 32#64) rest

/-- Owned 16-byte `BrepVkabStepKnot` at `p`. -/
@[expose] public def VkabStepKnotAt (p : BitVec 64) (k : VkabStepKnotModel) : Mem 64 → Prop :=
  fun m =>
    vkabInI64 k.uS ∧ k.mult < 2 ^ 64 ∧
    array64 p [BitVec.ofInt 64 k.uS, BitVec.ofNat 64 k.mult] m

/-- Owned contiguous array of 16-byte `BrepVkabStepKnot` records. -/
@[expose] public def VkabStepKnotArrayAt (base : BitVec 64) :
    List VkabStepKnotModel → Mem 64 → Prop
  | [] => emp
  | k :: rest => VkabStepKnotAt base k ⋆ VkabStepKnotArrayAt (base + 16#64) rest

/-- Owned 16-byte `BrepVkabStepPt2` at `p`. -/
@[expose] public def VkabStepPt2At (p : BitVec 64) (q : VkabStepPt2Model) : Mem 64 → Prop :=
  fun m =>
    vkabInI64 q.uS ∧ vkabInI64 q.vS ∧
    array64 p [BitVec.ofInt 64 q.uS, BitVec.ofInt 64 q.vS] m

/-- Owned contiguous array of 16-byte `BrepVkabStepPt2` records. -/
@[expose] public def VkabStepPt2ArrayAt (base : BitVec 64) :
    List VkabStepPt2Model → Mem 64 → Prop
  | [] => emp
  | q :: rest => VkabStepPt2At base q ⋆ VkabStepPt2ArrayAt (base + 16#64) rest

/-- Owned 32-byte `BrepVkabStepPcurve` at `p`. -/
@[expose] public def VkabStepPcurveAt (p : BitVec 64) (pc : VkabStepPcurveModel) : Mem 64 → Prop :=
  fun m =>
    pc.faceId < 2 ^ 32 ∧ pc.deg < 2 ^ 32 ∧ pc.ptStart < 2 ^ 32 ∧
    pc.ptCnt < 2 ^ 32 ∧ pc.knotStart < 2 ^ 32 ∧ pc.knotCnt < 2 ^ 32 ∧
    (array (t := i32) p
       [ BitVec.ofNat 32 pc.faceId, BitVec.ofNat 32 pc.deg, BitVec.ofNat 32 pc.ptStart,
         BitVec.ofNat 32 pc.ptCnt, BitVec.ofNat 32 pc.knotStart, BitVec.ofNat 32 pc.knotCnt ] ⋆
     cell64 (p + 24#64) 0#64) m

/-- Owned contiguous array of 32-byte `BrepVkabStepPcurve` records. -/
@[expose] public def VkabStepPcurveArrayAt (base : BitVec 64) :
    List VkabStepPcurveModel → Mem 64 → Prop
  | [] => emp
  | pc :: rest => VkabStepPcurveAt base pc ⋆ VkabStepPcurveArrayAt (base + 32#64) rest

/-- Owned 144-byte `BrepVkabStepEdge` at `p`. -/
@[expose] public def VkabStepEdgeAt (p : BitVec 64) (e : VkabStepEdgeModel) : Mem 64 → Prop :=
  fun m =>
    e.geomEdgeId < 2 ^ 32 ∧ e.curveKind < 2 ^ 32 ∧ e.vStart < 2 ^ 32 ∧ e.vEnd < 2 ^ 32 ∧
    e.hePos < 2 ^ 32 ∧ e.heNeg < 2 ^ 32 ∧ e.bsDeg < 2 ^ 32 ∧ e.bsCtrlSt < 2 ^ 32 ∧
    e.bsCtrlCnt < 2 ^ 32 ∧ e.bsKnotSt < 2 ^ 32 ∧ e.bsKnotCnt < 2 ^ 32 ∧
    e.pcStart < 2 ^ 32 ∧ e.pcCnt < 2 ^ 32 ∧ e.param0S < 2 ^ 64 ∧ e.param1S < 2 ^ 64 ∧
    vkabInI64 e.frame.orig.xS ∧ vkabInI64 e.frame.orig.yS ∧ vkabInI64 e.frame.orig.zS ∧
    vkabInI64 e.frame.ax.xS ∧ vkabInI64 e.frame.ax.yS ∧ vkabInI64 e.frame.ax.zS ∧
    vkabInI64 e.frame.refDir.xS ∧ vkabInI64 e.frame.refDir.yS ∧ vkabInI64 e.frame.refDir.zS ∧
    (array (t := i32) p
       [ BitVec.ofNat 32 e.geomEdgeId, BitVec.ofNat 32 e.curveKind,
         BitVec.ofNat 32 e.vStart, BitVec.ofNat 32 e.vEnd,
         BitVec.ofNat 32 e.hePos, BitVec.ofNat 32 e.heNeg,
         BitVec.ofNat 32 e.bsDeg, BitVec.ofNat 32 e.bsCtrlSt, BitVec.ofNat 32 e.bsCtrlCnt,
         BitVec.ofNat 32 e.bsKnotSt, BitVec.ofNat 32 e.bsKnotCnt,
         BitVec.ofNat 32 e.pcStart, BitVec.ofNat 32 e.pcCnt, 0#32 ] ⋆
     array64 (p + 56#64)
       [ BitVec.ofInt 64 e.frame.orig.xS, BitVec.ofInt 64 e.frame.orig.yS,
         BitVec.ofInt 64 e.frame.orig.zS, BitVec.ofInt 64 e.frame.ax.xS,
         BitVec.ofInt 64 e.frame.ax.yS, BitVec.ofInt 64 e.frame.ax.zS,
         BitVec.ofInt 64 e.frame.refDir.xS, BitVec.ofInt 64 e.frame.refDir.yS,
         BitVec.ofInt 64 e.frame.refDir.zS, BitVec.ofNat 64 e.param0S,
         BitVec.ofNat 64 e.param1S ]) m

/-- Owned contiguous array of 144-byte `BrepVkabStepEdge` records. -/
@[expose] public def VkabStepEdgeArrayAt (base : BitVec 64) :
    List VkabStepEdgeModel → Mem 64 → Prop
  | [] => emp
  | e :: rest => VkabStepEdgeAt base e ⋆ VkabStepEdgeArrayAt (base + 144#64) rest

/-- Owned 32-byte `BrepVkabStepHe` at `p`. -/
@[expose] public def VkabStepHeAt (p : BitVec 64) (he : VkabStepHeModel) : Mem 64 → Prop :=
  fun m =>
    he.geomEdgeId < 2 ^ 32 ∧ he.sense < 2 ^ 32 ∧ he.loopId < 2 ^ 32 ∧ he.twin < 2 ^ 32 ∧
    he.next < 2 ^ 32 ∧ he.prev < 2 ^ 32 ∧ he.shellId < 2 ^ 32 ∧
    array (t := i32) p
      [ BitVec.ofNat 32 he.geomEdgeId, BitVec.ofNat 32 he.sense, BitVec.ofNat 32 he.loopId,
        BitVec.ofNat 32 he.twin, BitVec.ofNat 32 he.next, BitVec.ofNat 32 he.prev,
        BitVec.ofNat 32 he.shellId, 0#32 ] m

/-- Owned contiguous array of 32-byte `BrepVkabStepHe` records. -/
@[expose] public def VkabStepHeArrayAt (base : BitVec 64) :
    List VkabStepHeModel → Mem 64 → Prop
  | [] => emp
  | he :: rest => VkabStepHeAt base he ⋆ VkabStepHeArrayAt (base + 32#64) rest

/-- Owned 16-byte `BrepVkabStepLoop` at `p`. -/
@[expose] public def VkabStepLoopAt (p : BitVec 64) (lp : VkabStepLoopModel) : Mem 64 → Prop :=
  fun m =>
    lp.heStart < 2 ^ 32 ∧ lp.heCnt < 2 ^ 32 ∧ lp.isOuter < 2 ^ 32 ∧ lp.faceId < 2 ^ 32 ∧
    array (t := i32) p
      [ BitVec.ofNat 32 lp.heStart, BitVec.ofNat 32 lp.heCnt,
        BitVec.ofNat 32 lp.isOuter, BitVec.ofNat 32 lp.faceId ] m

/-- Owned contiguous array of 16-byte `BrepVkabStepLoop` records. -/
@[expose] public def VkabStepLoopArrayAt (base : BitVec 64) :
    List VkabStepLoopModel → Mem 64 → Prop
  | [] => emp
  | lp :: rest => VkabStepLoopAt base lp ⋆ VkabStepLoopArrayAt (base + 16#64) rest

/-- Owned 128-byte `BrepVkabStepFace` at `p`. -/
@[expose] public def VkabStepFaceAt (p : BitVec 64) (f : VkabStepFaceModel) : Mem 64 → Prop :=
  fun m =>
    f.faceId < 2 ^ 32 ∧ f.shellId < 2 ^ 32 ∧ f.surfKind < 2 ^ 32 ∧ f.orient < 2 ^ 32 ∧
    f.loopStart < 2 ^ 32 ∧ f.loopCnt < 2 ^ 32 ∧ f.rMajorS < 2 ^ 64 ∧ f.rMinorS < 2 ^ 64 ∧
    vkabInI64 f.frame.orig.xS ∧ vkabInI64 f.frame.orig.yS ∧ vkabInI64 f.frame.orig.zS ∧
    vkabInI64 f.frame.ax.xS ∧ vkabInI64 f.frame.ax.yS ∧ vkabInI64 f.frame.ax.zS ∧
    vkabInI64 f.frame.refDir.xS ∧ vkabInI64 f.frame.refDir.yS ∧ vkabInI64 f.frame.refDir.zS ∧
    (array (t := i32) p
       [ BitVec.ofNat 32 f.faceId, BitVec.ofNat 32 f.shellId, BitVec.ofNat 32 f.surfKind,
         BitVec.ofNat 32 f.orient, BitVec.ofNat 32 f.loopStart, BitVec.ofNat 32 f.loopCnt ] ⋆
     array64 (p + 24#64)
       [ BitVec.ofInt 64 f.frame.orig.xS, BitVec.ofInt 64 f.frame.orig.yS,
         BitVec.ofInt 64 f.frame.orig.zS, BitVec.ofInt 64 f.frame.ax.xS,
         BitVec.ofInt 64 f.frame.ax.yS, BitVec.ofInt 64 f.frame.ax.zS,
         BitVec.ofInt 64 f.frame.refDir.xS, BitVec.ofInt 64 f.frame.refDir.yS,
         BitVec.ofInt 64 f.frame.refDir.zS, BitVec.ofNat 64 f.rMajorS,
         BitVec.ofNat 64 f.rMinorS, 0#64, 0#64 ]) m

/-- Owned contiguous array of 128-byte `BrepVkabStepFace` records. -/
@[expose] public def VkabStepFaceArrayAt (base : BitVec 64) :
    List VkabStepFaceModel → Mem 64 → Prop
  | [] => emp
  | f :: rest => VkabStepFaceAt base f ⋆ VkabStepFaceArrayAt (base + 128#64) rest

/-- Owned 32-byte `BrepVkabStepShell` at `p`. -/
@[expose] public def VkabStepShellAt (p : BitVec 64) (sc : VkabStepShellModel) : Mem 64 → Prop :=
  fun m =>
    sc.shellId < 2 ^ 32 ∧ sc.solidId < 2 ^ 32 ∧ sc.isVoid < 2 ^ 32 ∧
    sc.faceStart < 2 ^ 32 ∧ sc.faceCnt < 2 ^ 32 ∧
    (array (t := i32) p
       [ BitVec.ofNat 32 sc.shellId, BitVec.ofNat 32 sc.solidId, BitVec.ofNat 32 sc.isVoid,
         BitVec.ofNat 32 sc.faceStart, BitVec.ofNat 32 sc.faceCnt, 0#32 ] ⋆
     cell64 (p + 24#64) 0#64) m

/-- Owned contiguous array of 32-byte `BrepVkabStepShell` records. -/
@[expose] public def VkabStepShellArrayAt (base : BitVec 64) :
    List VkabStepShellModel → Mem 64 → Prop
  | [] => emp
  | sc :: rest => VkabStepShellAt base sc ⋆ VkabStepShellArrayAt (base + 32#64) rest

/-- Owned 16-byte `BrepVkabStepSolid` at `p`. -/
@[expose] public def VkabStepSolidAt (p : BitVec 64) (so : VkabStepSolidModel) : Mem 64 → Prop :=
  fun m =>
    so.solidId < 2 ^ 32 ∧ so.shellStart < 2 ^ 32 ∧ so.shellCnt < 2 ^ 32 ∧
    array (t := i32) p
      [ BitVec.ofNat 32 so.solidId, BitVec.ofNat 32 so.shellStart,
        BitVec.ofNat 32 so.shellCnt, 0#32 ] m

/-- Owned contiguous array of 16-byte `BrepVkabStepSolid` records. -/
@[expose] public def VkabStepSolidArrayAt (base : BitVec 64) :
    List VkabStepSolidModel → Mem 64 → Prop
  | [] => emp
  | so :: rest => VkabStepSolidAt base so ⋆ VkabStepSolidArrayAt (base + 16#64) rest

/-- Owned 192-byte `BrepVkabStepV3Desc` descriptor populated with exact pointers & counts. -/
@[expose] public def VkabStepV3DescAt (descPtr dvp dcp dkp dp2p dpcp dep dhp dlp dfp dshp dsop :
    BitVec 64) (h : VkabShellHdrModel) (stepFlags : Nat) : Mem 64 → Prop :=
  array64 descPtr
    [ dvp, BitVec.ofNat 64 h.nVerts, dcp, BitVec.ofNat 64 h.nCtrlPts,
      dkp, BitVec.ofNat 64 h.nKnots, dp2p, BitVec.ofNat 64 h.nPcurvePts,
      dpcp, BitVec.ofNat 64 h.nPcurves, dep, BitVec.ofNat 64 h.nEdges,
      dhp, BitVec.ofNat 64 h.nHes, dlp, BitVec.ofNat 64 h.nLoops,
      dfp, BitVec.ofNat 64 h.nFaces, dshp, BitVec.ofNat 64 h.nShells,
      dsop, BitVec.ofNat 64 h.nSolids, BitVec.ofNat 64 stepFlags, 0#64 ]

/-- Exact owned packed geometry output region written by `brep_vkab_pack_step_v3_geom`. -/
@[expose] public def VkabStepV3PackedGeomAt (sbPtr : BitVec 64) (sh : VkabShellModel)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ dvp dcp dkp dp2p dpcp dep : BitVec 64,
    dvp ≠ 0#64 ∧ dep ≠ 0#64 ∧
    (0 < sh.ctrlPts.length → dcp ≠ 0#64) ∧ (0 < sh.knots.length → dkp ≠ 0#64) ∧
    (0 < sh.pcurvePts.length → dp2p ≠ 0#64) ∧ (0 < sh.pcurves.length → dpcp ≠ 0#64) ∧
    loadVal m i64 sbPtr = some dvp ∧ loadVal m i64 (sbPtr + 16#64) = some dcp ∧
    loadVal m i64 (sbPtr + 32#64) = some dkp ∧ loadVal m i64 (sbPtr + 48#64) = some dp2p ∧
    loadVal m i64 (sbPtr + 64#64) = some dpcp ∧ loadVal m i64 (sbPtr + 80#64) = some dep ∧
    (VkabStepVertArrayAt dvp (vkabPackStepV3Verts sh) ⋆
     VkabStepCtrlPtArrayAt dcp sh.ctrlPts ⋆
     VkabStepKnotArrayAt dkp sh.knots ⋆
     VkabStepPt2ArrayAt dp2p sh.pcurvePts ⋆
     VkabStepPcurveArrayAt dpcp sh.pcurves ⋆
     VkabStepEdgeArrayAt dep (vkabPackStepV3Edges sh) ⋆ R) m

/-- Exact owned packed `BrepStepV3Desc` + all 11 backing arrays written by
`brep_vkab_pack_step_v3_desc` (directly implying Stage V4b `StepV3SceneLiveAt`). -/
@[expose] public def VkabStepV3PackedSceneAt (descPtr : BitVec 64) (sh : VkabShellModel)
    (stepFlags : Nat) : Mem 64 → Prop :=
  fun m =>
    ∃ dvp dcp dkp dp2p dpcp dep dhp dlp dfp dshp dsop : BitVec 64,
      dvp ≠ 0#64 ∧ dep ≠ 0#64 ∧ dhp ≠ 0#64 ∧ dlp ≠ 0#64 ∧
      dfp ≠ 0#64 ∧ dshp ≠ 0#64 ∧ dsop ≠ 0#64 ∧
      (0 < sh.ctrlPts.length → dcp ≠ 0#64) ∧ (0 < sh.knots.length → dkp ≠ 0#64) ∧
      (0 < sh.pcurvePts.length → dp2p ≠ 0#64) ∧ (0 < sh.pcurves.length → dpcp ≠ 0#64) ∧
      (VkabStepVertArrayAt dvp (vkabPackStepV3Verts sh) ⋆
       VkabStepCtrlPtArrayAt dcp sh.ctrlPts ⋆
       VkabStepKnotArrayAt dkp sh.knots ⋆
       VkabStepPt2ArrayAt dp2p sh.pcurvePts ⋆
       VkabStepPcurveArrayAt dpcp sh.pcurves ⋆
       VkabStepEdgeArrayAt dep (vkabPackStepV3Edges sh) ⋆
       VkabStepHeArrayAt dhp sh.hes ⋆
       VkabStepLoopArrayAt dlp sh.loops ⋆
       VkabStepFaceArrayAt dfp (vkabPackStepV3Faces sh) ⋆
       VkabStepShellArrayAt dshp sh.shells ⋆
       VkabStepSolidArrayAt dsop sh.solids ⋆
       VkabStepV3DescAt descPtr dvp dcp dkp dp2p dpcp dep dhp dlp dfp dshp dsop
         sh.hdr stepFlags) m

/-- Writable 128-byte `BrepVkabStepFace` slot at `p`. -/
@[expose] public def VkabStepFaceSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ (w32 : List (BitVec 32)) (w64 : List (BitVec 64)),
    w32.length = 6 ∧ w64.length = 13 ∧
    (array (t := i32) p w32 ⋆ array64 (p + 24#64) w64) m

/-- Owned `n` `BrepVkabStepFace` slots. -/
@[expose] public def VkabStepFaceSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkabStepFaceSlot base ⋆ VkabStepFaceSlots (base + 128#64) n

/-- Writable 144-byte `BrepVkabStepEdge` slot at `p`. -/
@[expose] public def VkabStepEdgeSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ (w32 : List (BitVec 32)) (w64 : List (BitVec 64)),
    w32.length = 14 ∧ w64.length = 11 ∧
    (array (t := i32) p w32 ⋆ array64 (p + 56#64) w64) m

/-- Owned `n` `BrepVkabStepEdge` slots. -/
@[expose] public def VkabStepEdgeSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkabStepEdgeSlot base ⋆ VkabStepEdgeSlots (base + 144#64) n

/-- Writable 32-byte `BrepVkabStepPcurve` slot at `p` (`6 × u32 + 1 × u64`). -/
@[expose] public def VkabStepPcurveSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ (w32 : List (BitVec 32)) (w64 : BitVec 64),
    w32.length = 6 ∧ (array (t := i32) p w32 ⋆ cell64 (p + 24#64) w64) m

/-- Owned `n` `BrepVkabStepPcurve` slots. -/
@[expose] public def VkabStepPcurveSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkabStepPcurveSlot base ⋆ VkabStepPcurveSlots (base + 32#64) n

/-- Writable 32-byte `BrepVkabStepShell` slot at `p` (`6 × u32 + 1 × u64`). -/
@[expose] public def VkabStepShellSlot (p : BitVec 64) : Mem 64 → Prop :=
  VkabStepPcurveSlot p

/-- Owned `n` `BrepVkabStepShell` slots. -/
@[expose] public def VkabStepShellSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkabStepShellSlot base ⋆ VkabStepShellSlots (base + 32#64) n

/-- Writable `n` 16-byte `4 × u32` slots (`BrepVkabStepLoop` / `BrepVkabStepSolid`). -/
@[expose] public def VkabU32x4Slots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 =>
    (fun m => ∃ ws : List (BitVec 32), ws.length = 4 ∧ array (t := i32) base ws m) ⋆
    VkabU32x4Slots (base + 16#64) n

/-- Writable 192-byte `BrepVkabStepV3Desc` slot at `p` (`24 × u64`). -/
@[expose] public def VkabStepV3DescSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 24 ∧ array64 p ws m

/-- Bundled writable target geometry region for `brep_vkab_pack_step_v3_geom`. -/
@[expose] public def VkabStepGeomTargetAt (sbPtr : BitVec 64) (h : VkabShellHdrModel)
    (vCap cCap kCap p2Cap pcCap eCap : Nat) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ vp cp kp p2p pcp ep : BitVec 64,
    vCap < 2 ^ 64 ∧ cCap < 2 ^ 64 ∧ kCap < 2 ^ 64 ∧
    p2Cap < 2 ^ 64 ∧ pcCap < 2 ^ 64 ∧ eCap < 2 ^ 64 ∧
    loadVal m i64 sbPtr = some vp ∧ loadVal m i64 (sbPtr + 8#64) = some (BitVec.ofNat 64 vCap) ∧
    loadVal m i64 (sbPtr + 16#64) = some cp ∧
    loadVal m i64 (sbPtr + 24#64) = some (BitVec.ofNat 64 cCap) ∧
    loadVal m i64 (sbPtr + 32#64) = some kp ∧
    loadVal m i64 (sbPtr + 40#64) = some (BitVec.ofNat 64 kCap) ∧
    loadVal m i64 (sbPtr + 48#64) = some p2p ∧
    loadVal m i64 (sbPtr + 56#64) = some (BitVec.ofNat 64 p2Cap) ∧
    loadVal m i64 (sbPtr + 64#64) = some pcp ∧
    loadVal m i64 (sbPtr + 72#64) = some (BitVec.ofNat 64 pcCap) ∧
    loadVal m i64 (sbPtr + 80#64) = some ep ∧
    loadVal m i64 (sbPtr + 88#64) = some (BitVec.ofNat 64 eCap) ∧
    (vp ≠ 0#64 ∧ ep ≠ 0#64 ∧ (0 < h.nCtrlPts → cp ≠ 0#64) ∧ (0 < h.nKnots → kp ≠ 0#64) ∧
      (0 < h.nPcurvePts → p2p ≠ 0#64) ∧ (0 < h.nPcurves → pcp ≠ 0#64)) ∧
    ((h.nVerts ≤ vCap ∧ h.nCtrlPts ≤ cCap ∧ h.nKnots ≤ kCap ∧ h.nPcurvePts ≤ p2Cap ∧
      h.nPcurves ≤ pcCap ∧ h.nEdges ≤ eCap) →
      (∀ mR, R mR →
        loadVal mR i64 sbPtr = some vp ∧ loadVal mR i64 (sbPtr + 16#64) = some cp ∧
        loadVal mR i64 (sbPtr + 32#64) = some kp ∧ loadVal mR i64 (sbPtr + 48#64) = some p2p ∧
        loadVal mR i64 (sbPtr + 64#64) = some pcp ∧ loadVal mR i64 (sbPtr + 80#64) = some ep) ∧
      (VkabWord64Slots vp (4 * h.nVerts) ⋆ VkabWord64Slots cp (4 * h.nCtrlPts) ⋆
       VkabWord64Slots kp (2 * h.nKnots) ⋆ VkabWord64Slots p2p (2 * h.nPcurvePts) ⋆
       VkabStepPcurveSlots pcp h.nPcurves ⋆ VkabStepEdgeSlots ep h.nEdges ⋆ R) m)

/-! ## 4. Bundled Precondition / Postcondition Helpers (`<= 12` conjuncts per `Spec.XFree`) -/

/-- Bundled owned writable arrays for `brep_vkab_fast_build_cells_and_walls`. -/
@[expose] public def VkabFastOutRegion (outPtr cPtr poPtr bfPtr : BitVec 64)
    (cCap pCap bCap : Nat) (nCells nPatches : Nat) (m : Mem 64) : Prop :=
  cCap < 2 ^ 64 ∧ pCap < 2 ^ 64 ∧ bCap < 2 ^ 64 ∧
  cPtr ≠ 0#64 ∧ poPtr ≠ 0#64 ∧ bfPtr ≠ 0#64 ∧
  (∀ c : Nat, c < nCells →
    cPtr + BitVec.ofNat 64 (64 * c) + 8#64 ≠ 0#64 ∧
    cPtr + BitVec.ofNat 64 (64 * c) + 16#64 ≠ 0#64) ∧
  (cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
   cell64 (outPtr + 16#64) poPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 pCap) ⋆
   cell64 (outPtr + 32#64) bfPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 bCap) ⋆
   VkabWord64Slots (outPtr + 48#64) 2 ⋆
   (if nCells ≤ cCap ∧ nPatches ≤ pCap ∧ nPatches ≤ bCap then
      VkabWord64Slots cPtr (8 * nCells) ⋆
      VkabWord64Slots poPtr (8 * nPatches) ⋆
      VkabWord64Slots bfPtr (8 * nPatches)
    else emp)) m

/-- Bundled read-only input descriptor for `brep_vkab_fast_build_cells_and_walls`. -/
@[expose] public def VkabFastInRoAt (inpPtr : BitVec 64) (solA solB : VkabSolidDescModel)
    (wits : List VkabCellWitnessModel) (patches : List VkabPatchInModel)
    (scrPtr : BitVec 64) (scrCap op nSurfsAll : Nat) (m : Mem 64) : Prop :=
  ∃ aPtr bPtr wPtr pPtr : BitVec 64,
    aPtr ≠ 0#64 ∧ bPtr ≠ 0#64 ∧ wPtr ≠ 0#64 ∧ pPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
    wits.length < 2 ^ 57 ∧ patches.length < 2 ^ 57 ∧ scrCap < 2 ^ 64 ∧
    op < 2 ^ 64 ∧ nSurfsAll < 2 ^ 64 ∧
    loadVal m i64 inpPtr = some aPtr ∧
    loadVal m i64 (inpPtr + 8#64) = some bPtr ∧
    loadVal m i64 (inpPtr + 16#64) = some wPtr ∧
    loadVal m i64 (inpPtr + 24#64) = some (BitVec.ofNat 64 wits.length) ∧
    loadVal m i64 (inpPtr + 32#64) = some pPtr ∧
    loadVal m i64 (inpPtr + 40#64) = some (BitVec.ofNat 64 patches.length) ∧
    loadVal m i64 (inpPtr + 48#64) = some scrPtr ∧
    loadVal m i64 (inpPtr + 56#64) = some (BitVec.ofNat 64 scrCap) ∧
    loadVal m i64 (inpPtr + 64#64) = some (BitVec.ofNat 64 op) ∧
    loadVal m i64 (inpPtr + 72#64) = some (BitVec.ofNat 64 nSurfsAll) ∧
    VkabSolidDescRoAt aPtr solA m ∧ VkabSolidDescRoAt bPtr solB m ∧
    (∀ (i : Nat) (hi : i < wits.length),
      VkabCellWitnessRoAt (wPtr + BitVec.ofNat 64 (64 * i)) (wits[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < patches.length),
      VkabPatchInRoAt (pPtr + BitVec.ofNat 64 (64 * i)) (patches[i]'hi) m)

/-- Read-only input bundle for `brep_vkab_cad_escalate_regularize`. -/
@[expose] public def VkabCadInRoAt (inpPtr : BitVec 64) (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (wits : List VkabCellWitnessModel)
    (adjs : List AtotalCadAdjModel) (sheets : List AtotalSheetModel)
    (scrPtr : BitVec 64) (scrCap op : Nat) (m : Mem 64) : Prop :=
  ∃ aPtr bPtr basePtr wPtr adjPtr shPtr : BitVec 64,
    aPtr ≠ 0#64 ∧ bPtr ≠ 0#64 ∧ basePtr ≠ 0#64 ∧ wPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
    (0 < adjs.length → adjPtr ≠ 0#64) ∧ (0 < sheets.length → shPtr ≠ 0#64) ∧
    base.length < 2 ^ 58 ∧ wits.length < 2 ^ 57 ∧ adjs.length < 2 ^ 58 ∧
    sheets.length < 2 ^ 58 ∧ scrCap < 2 ^ 64 ∧ op < 2 ^ 64 ∧
    loadVal m i64 inpPtr = some aPtr ∧
    loadVal m i64 (inpPtr + 8#64) = some bPtr ∧
    loadVal m i64 (inpPtr + 16#64) = some basePtr ∧
    loadVal m i64 (inpPtr + 24#64) = some (BitVec.ofNat 64 base.length) ∧
    loadVal m i64 (inpPtr + 32#64) = some wPtr ∧
    loadVal m i64 (inpPtr + 40#64) = some (BitVec.ofNat 64 wits.length) ∧
    loadVal m i64 (inpPtr + 48#64) = some adjPtr ∧
    loadVal m i64 (inpPtr + 56#64) = some (BitVec.ofNat 64 adjs.length) ∧
    loadVal m i64 (inpPtr + 64#64) = some shPtr ∧
    loadVal m i64 (inpPtr + 72#64) = some (BitVec.ofNat 64 sheets.length) ∧
    loadVal m i64 (inpPtr + 80#64) = some scrPtr ∧
    loadVal m i64 (inpPtr + 88#64) = some (BitVec.ofNat 64 scrCap) ∧
    loadVal m i64 (inpPtr + 96#64) = some (BitVec.ofNat 64 op) ∧
    VkabSolidDescRoAt aPtr solA m ∧ VkabSolidDescRoAt bPtr solB m ∧
    (∀ (i : Nat) (hi : i < base.length),
      VkabAtotalBaseRoAt (basePtr + BitVec.ofNat 64 (32 * i)) (base[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < wits.length),
      VkabCellWitnessRoAt (wPtr + BitVec.ofNat 64 (64 * i)) (wits[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < adjs.length),
      VkabAtotalAdjRoAt (adjPtr + BitVec.ofNat 64 (32 * i)) (adjs[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sheets.length),
      VkabAtotalSheetRoAt (shPtr + BitVec.ofNat 64 (32 * i)) (sheets[i]'hi) m)

/-- Owned writable output bundle for `brep_vkab_cad_escalate_regularize`. -/
@[expose] public def VkabCadOutRegion (outPtr cPtr bfPtr : BitVec 64)
    (cCap bCap nCells nSheets : Nat) (m : Mem 64) : Prop :=
  cCap < 2 ^ 64 ∧ bCap < 2 ^ 64 ∧ cPtr ≠ 0#64 ∧ bfPtr ≠ 0#64 ∧
  outPtr + 32#64 ≠ 0#64 ∧ outPtr + 40#64 ≠ 0#64 ∧
  (cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
   cell64 (outPtr + 16#64) bfPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 bCap) ⋆
   VkabWord64Slots (outPtr + 32#64) 2 ⋆
   (if nCells ≤ cCap ∧ nSheets ≤ bCap then
      VkabAtotalCell3Slots cPtr nCells ⋆ VkabU32x8Slots bfPtr nSheets
    else emp)) m

/-- Owned writable output bundle for `brep_vkab_decompose_branch_pinches`. -/
@[expose] public def VkabPinchOutRegion (outPtr twPtr : BitVec 64)
    (twCap nSec : Nat) (m : Mem 64) : Prop :=
  twCap < 2 ^ 64 ∧ nSec < 2 ^ 64 ∧ twPtr ≠ 0#64 ∧
  (cell64 outPtr twPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 twCap) ⋆
   VkabWord64Slots (outPtr + 16#64) 1 ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 nSec) ⋆
   VkabU32x8Slots twPtr twCap) m

/-- Bundled postcondition for `brep_vkab_fast_build_cells_and_walls` (exact arrays + `iff`). -/
@[expose] public def VkabFastBuildPost (rc : BitVec 64) (outPtr cPtr poPtr bfPtr : BitVec 64)
    (solA solB : VkabSolidDescModel) (wits : List VkabCellWitnessModel)
    (patches : List VkabPatchInModel) (scrPtr : BitVec 64)
    (scrCap op nSurfsAll cCap pCap bCap : Nat) (R : Mem 64 → Prop)
    (m' : Mem 64) : Prop :=
  (rc = BitVec.ofNat 64 vkabOk ↔
    VkabFastBuildValid solA solB wits patches scrCap op nSurfsAll cCap pCap bCap) ∧
  (rc = BitVec.ofNat 64 vkabOk →
    let cells' := vkabFastBuildCells solA solB op wits
    let patches' := patches.map (vkabFastUpdatePatch cells')
    let bnd' := vkabFastExtractBnd cells' patches
    (cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
     cell64 (outPtr + 16#64) poPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 pCap) ⋆
     cell64 (outPtr + 32#64) bfPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 bCap) ⋆
     cell64 (outPtr + 48#64) (BitVec.ofNat 64 bnd'.length) ⋆
     cell64 (outPtr + 56#64) (BitVec.ofNat 64 (patches.length - bnd'.length)) ⋆
     VkabQcsgCellArrayAt cPtr cells' ⋆ VkabQcsgPatchArrayAt poPtr patches' ⋆
     VkabQcsgOutFaceArrayAt bfPtr bnd' ⋆
     VkabWord64Slots (bfPtr + BitVec.ofNat 64 (64 * bnd'.length))
       (8 * (patches.length - bnd'.length)) ⋆
     VkabWord64Slots scrPtr scrCap ⋆ R) m')

/-- Bundled postcondition for `brep_vkab_decompose_branch_pinches` (exact twins + `iff` + `R`). -/
@[expose] public def VkabDecomposePinchesPost (rc : BitVec 64) (sPtr outPtr twPtr : BitVec 64)
    (cells : List AtotalCadCell3Model) (brs : List AtotalBranchModel)
    (secs : List AtotalJetSectorModel) (twCap : Nat) (R : Mem 64 → Prop)
    (m' : Mem 64) : Prop :=
  (rc = BitVec.ofNat 64 vkabOk ↔ VkabDecomposePinchesValid cells brs secs twCap) ∧
  (rc = BitVec.ofNat 64 vkabOk →
    ∃ secs' : List AtotalJetSectorModel,
      atotalSortAllBranchesAux secs brs = some secs' ∧
      let twins' := vkabDecomposeAllPinches cells brs secs'
      twins'.length ≤ twCap ∧
      (∀ (b : Nat) (hb : b < brs.length),
        let br := brs[b]'hb
        AtotalPinchTwinsValid
          (vkabDecomposeBranchPinch cells secs' b br.sectorFirst br.sectorDeg)) ∧
      (VkabJetSectorArrayAt sPtr secs' ⋆
       cell64 outPtr twPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 twCap) ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 twins'.length) ⋆
       cell64 (outPtr + 24#64) (BitVec.ofNat 64 secs.length) ⋆
       VkabAtotalPinchTwinArrayAt twPtr twins' ⋆
       VkabU32x8Slots (twPtr + BitVec.ofNat 64 (32 * twins'.length)) (twCap - twins'.length) ⋆
       R) m')

/-- Bundled postcondition for `brep_vkab_cad_escalate_regularize` (exact CAD outputs + `iff`). -/
@[expose] public def VkabCadEscalatePost (rc : BitVec 64) (outPtr cPtr bfPtr scrPtr : BitVec 64)
    (solA solB : VkabSolidDescModel) (base : List AtotalBaseCell2DModel)
    (wits : List VkabCellWitnessModel) (adjs : List AtotalCadAdjModel)
    (sheets : List AtotalSheetModel) (scrCap op cCap bCap : Nat) (R : Mem 64 → Prop)
    (m' : Mem 64) : Prop :=
  (rc = BitVec.ofNat 64 vkabOk ↔
    VkabCadEscalateValid solA solB base wits adjs sheets scrCap op cCap bCap) ∧
  (rc = BitVec.ofNat 64 vkabOk →
    let cells3' := atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op
    let bnd' := atotalExtractRegBoundary cells3' sheets
    let nKill := vkabCadKilledLowCount base cells3'
    cells3'.length = wits.length ∧ bnd'.length ≤ sheets.length ∧ nKill ≤ wits.length ∧
    (cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
     cell64 (outPtr + 16#64) bfPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 bCap) ⋆
     cell64 (outPtr + 32#64) (BitVec.ofNat 64 bnd'.length) ⋆
     cell64 (outPtr + 40#64) (BitVec.ofNat 64 nKill) ⋆
     VkabAtotalCell3OutArrayAt cPtr cells3' ⋆
     VkabAtotalBndFaceArrayAt bfPtr bnd' ⋆
     VkabU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * bnd'.length)) (sheets.length - bnd'.length) ⋆
     VkabWord64Slots scrPtr scrCap ⋆ R) m')

/-- Bundled owned StepV3 target region for `brep_vkab_pack_step_v3_desc`. -/
@[expose] public def VkabStepV3TargetRegion (sbPtr descPtr : BitVec 64) (h : VkabShellHdrModel)
    (caps : VkabShellCaps) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ vp cp kp p2p pcp ep hp lp fp shp sop : BitVec 64,
    vp ≠ 0#64 ∧ ep ≠ 0#64 ∧ hp ≠ 0#64 ∧ lp ≠ 0#64 ∧ fp ≠ 0#64 ∧ shp ≠ 0#64 ∧ sop ≠ 0#64 ∧
    (0 < h.nCtrlPts → cp ≠ 0#64) ∧ (0 < h.nKnots → kp ≠ 0#64) ∧
    (0 < h.nPcurvePts → p2p ≠ 0#64) ∧ (0 < h.nPcurves → pcp ≠ 0#64) ∧
    caps.vertsCap < 2 ^ 64 ∧ caps.ctrlCap < 2 ^ 64 ∧ caps.knotsCap < 2 ^ 64 ∧
    caps.pcurvePtCap < 2 ^ 64 ∧ caps.pcurvesCap < 2 ^ 64 ∧ caps.edgesCap < 2 ^ 64 ∧
    caps.hesCap < 2 ^ 64 ∧ caps.loopsCap < 2 ^ 64 ∧ caps.facesCap < 2 ^ 64 ∧
    caps.shellsCap < 2 ^ 64 ∧ caps.solidsCap < 2 ^ 64 ∧
    loadVal m i64 sbPtr = some vp ∧
    loadVal m i64 (sbPtr + 8#64) = some (BitVec.ofNat 64 caps.vertsCap) ∧
    loadVal m i64 (sbPtr + 16#64) = some cp ∧
    loadVal m i64 (sbPtr + 24#64) = some (BitVec.ofNat 64 caps.ctrlCap) ∧
    loadVal m i64 (sbPtr + 32#64) = some kp ∧
    loadVal m i64 (sbPtr + 40#64) = some (BitVec.ofNat 64 caps.knotsCap) ∧
    loadVal m i64 (sbPtr + 48#64) = some p2p ∧
    loadVal m i64 (sbPtr + 56#64) = some (BitVec.ofNat 64 caps.pcurvePtCap) ∧
    loadVal m i64 (sbPtr + 64#64) = some pcp ∧
    loadVal m i64 (sbPtr + 72#64) = some (BitVec.ofNat 64 caps.pcurvesCap) ∧
    loadVal m i64 (sbPtr + 80#64) = some ep ∧
    loadVal m i64 (sbPtr + 88#64) = some (BitVec.ofNat 64 caps.edgesCap) ∧
    loadVal m i64 (sbPtr + 96#64) = some hp ∧
    loadVal m i64 (sbPtr + 104#64) = some (BitVec.ofNat 64 caps.hesCap) ∧
    loadVal m i64 (sbPtr + 112#64) = some lp ∧
    loadVal m i64 (sbPtr + 120#64) = some (BitVec.ofNat 64 caps.loopsCap) ∧
    loadVal m i64 (sbPtr + 128#64) = some fp ∧
    loadVal m i64 (sbPtr + 136#64) = some (BitVec.ofNat 64 caps.facesCap) ∧
    loadVal m i64 (sbPtr + 144#64) = some shp ∧
    loadVal m i64 (sbPtr + 152#64) = some (BitVec.ofNat 64 caps.shellsCap) ∧
    loadVal m i64 (sbPtr + 160#64) = some sop ∧
    loadVal m i64 (sbPtr + 168#64) = some (BitVec.ofNat 64 caps.solidsCap) ∧
    (VkabStepV3BufCapsFit h caps →
      (∀ mR, R mR →
        loadVal mR i64 sbPtr = some vp ∧ loadVal mR i64 (sbPtr + 16#64) = some cp ∧
        loadVal mR i64 (sbPtr + 32#64) = some kp ∧ loadVal mR i64 (sbPtr + 48#64) = some p2p ∧
        loadVal mR i64 (sbPtr + 64#64) = some pcp ∧ loadVal mR i64 (sbPtr + 80#64) = some ep ∧
        loadVal mR i64 (sbPtr + 96#64) = some hp ∧ loadVal mR i64 (sbPtr + 112#64) = some lp ∧
        loadVal mR i64 (sbPtr + 128#64) = some fp ∧ loadVal mR i64 (sbPtr + 144#64) = some shp ∧
        loadVal mR i64 (sbPtr + 160#64) = some sop) ∧
      (VkabWord64Slots vp (4 * h.nVerts) ⋆ VkabWord64Slots cp (4 * h.nCtrlPts) ⋆
       VkabWord64Slots kp (2 * h.nKnots) ⋆ VkabWord64Slots p2p (2 * h.nPcurvePts) ⋆
       VkabStepPcurveSlots pcp h.nPcurves ⋆ VkabStepEdgeSlots ep h.nEdges ⋆
       VkabU32x8Slots hp h.nHes ⋆ VkabU32x4Slots lp h.nLoops ⋆
       VkabStepFaceSlots fp h.nFaces ⋆ VkabStepShellSlots shp h.nShells ⋆
       VkabU32x4Slots sop h.nSolids ⋆ VkabStepV3DescSlot descPtr ⋆ R) m)

/-- Read-only view of the 192-byte `BrepVkabPipelineCtx` header pointers & scalars. -/
@[expose] public def VkabPipelineCtxHdrAt (p : BitVec 64)
    (op stepFlags nSsiBr nSsiVt nAtBr topoCap : Nat)
    (ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
     linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP : BitVec 64)
    (m : Mem 64) : Prop :=
  op < 2 ^ 64 ∧ stepFlags < 2 ^ 64 ∧ nSsiBr < 2 ^ 64 ∧ nSsiVt < 2 ^ 64 ∧
  nAtBr < 2 ^ 64 ∧ topoCap < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 op) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 stepFlags) ∧
  loadVal m i64 (p + 16#64) = some ssiBrP ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 nSsiBr) ∧
  loadVal m i64 (p + 32#64) = some ssiVtP ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 nSsiVt) ∧
  loadVal m i64 (p + 48#64) = some fastInP ∧
  loadVal m i64 (p + 56#64) = some fastOutP ∧
  loadVal m i64 (p + 64#64) = some cadInP ∧
  loadVal m i64 (p + 72#64) = some cadOutP ∧
  loadVal m i64 (p + 80#64) = some atBrP ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofNat 64 nAtBr) ∧
  loadVal m i64 (p + 96#64) = some atSecP ∧
  loadVal m i64 (p + 104#64) = some pinchOutP ∧
  loadVal m i64 (p + 112#64) = some starP ∧
  loadVal m i64 (p + 120#64) = some linInP ∧
  loadVal m i64 (p + 128#64) = some topoOutP ∧
  loadVal m i64 (p + 136#64) = some (BitVec.ofNat 64 topoCap) ∧
  loadVal m i64 (p + 144#64) = some shHdrP ∧
  loadVal m i64 (p + 152#64) = some shBufsP ∧
  loadVal m i64 (p + 160#64) = some stBufsP ∧
  loadVal m i64 (p + 168#64) = some stDescP ∧
  loadVal m i64 (p + 176#64) = some escOutP ∧
  loadVal m i64 (p + 184#64) = some topoCntP

/-! ## 5. All `26` Arch-Free Exit-Insensitive `Spec` Function Contracts -/

/-- 1. `brep_vkab_umul64_hi`: exact unsigned high 64 bits `floor((ua * ub) / 2^64)`. -/
@[expose] public def vkabUmul64HiSpec : Spec [i64, i64] [i64] :=
  fun (ua, ub, ()) m Q _ =>
    Q (BitVec.ofNat 64 (vkabUmul64Hi ua.toNat ub.toNat), ()) m

/-- 2. `brep_vkab_mul128_hi`: exact signed high 64 bits `floor((a * b) / 2^64)`. -/
@[expose] public def vkabMul128HiSpec : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ =>
    Q (BitVec.ofInt 64 (vkabMul128Hi a.toInt b.toInt), ()) m

/-- 3. `brep_vkab_mul_u64_i64_hi`: exact unsigned×signed high 64 bits `floor((ux * c) / 2^64)`. -/
@[expose] public def vkabMulU64I64HiSpec : Spec [i64, i64] [i64] :=
  fun (ux, c, ()) m Q _ =>
    Q (BitVec.ofInt 64 (Int.ediv ((ux.toNat : Int) * c.toInt) (2 ^ 64 : Int)), ()) m

/-- 4. `brep_vkab_cmp_mul128`: exact overflow-free 128-bit `sign(a*b - c*d) ∈ {-1, 0, +1}`. -/
@[expose] public def vkabCmpMul128Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (a, b, c, d, ()) m Q _ =>
    Q (BitVec.ofInt 64 (vkabCmpMul128 a.toInt b.toInt c.toInt d.toInt), ()) m

/-- 5. `brep_vkab_i128_add_mul64`: exact signed 128-bit FMA `acc += (alo, ahi) * c`. -/
@[expose] public def vkabI128AddMul64Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (accPtr, alo, ahi, c, ()) m Q _ =>
    ∃ (acc : VkabI128Model) (R : Mem 64 → Prop),
      let prod : Int := (ahi.toInt * (2 ^ 64 : Int) + (alo.toNat : Int)) * c.toInt
      let tot : Int := vkabI128Val acc + prod
      (VkabI128At accPtr acc ⋆ R) m ∧
      -(2 ^ 127 : Int) ≤ tot ∧ tot < 2 ^ 127 ∧
      -(2 ^ 63 : Int) ≤ ahi.toInt * c.toInt ∧ ahi.toInt * c.toInt < 2 ^ 63 ∧
      ∀ m' : Mem 64,
        (VkabI128At accPtr (vkabI128OfInt tot) ⋆ R) m' →
        Q (BitVec.ofNat 64 vkabOk, ()) m'

/-- 6. `brep_vkab_check_surf`: fail-closed validator for 128-byte `BrepVkabSurf`. -/
@[expose] public def vkabCheckSurfSpec : Spec [i64] [i64] :=
  fun (sPtr, ()) m Q _ =>
    (sPtr = 0#64 ∧ Q (BitVec.ofNat 64 vkabErrDegenerate, ()) m) ∨
    (sPtr ≠ 0#64 ∧ ∃ s : VkabSurfModel,
      VkabSurfRoAt sPtr s m ∧
      ∀ rc : BitVec 64,
        (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrDegenerate) →
        (rc = BitVec.ofNat 64 vkabOk ↔ VkabSurfValid s) →
        Q (rc, ()) m)

/-- 7. `brep_vkab_eval_surf_sign`: exact zero-`sqrt` implicit surface sign `{-1, 0, +1}`. -/
@[expose] public def vkabEvalSurfSignSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (sPtr, px, py, pz, inw, ()) m Q _ =>
    (sPtr = 0#64 ∧ Q (BitVec.ofInt 64 vkabEvalErr, ()) m) ∨
    (sPtr ≠ 0#64 ∧ ∃ s : VkabSurfModel,
      VkabSurfRoAt sPtr s m ∧
      ∀ r : BitVec 64,
        let ok := inw.toNat ≤ 1 ∧ VkabSurfValid s ∧
          vkabInCoord px.toInt ∧ vkabInCoord py.toInt ∧ vkabInCoord pz.toInt
        (ok → r = BitVec.ofInt 64 (vkabSurfEvalSign s px.toInt py.toInt pz.toInt inw.toNat)) →
        (¬ ok → r = BitVec.ofInt 64 vkabEvalErr) →
        Q (r, ()) m)

/-- 8. `brep_vkab_eval_surf_grad`: exact sign + exact 128-bit world-space outward gradient. -/
@[expose] public def vkabEvalSurfGradSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (sPtr, px, py, pz, outPtr, ()) m Q _ =>
    ((outPtr = 0#64 ∨ sPtr = 0#64) ∧ Q (BitVec.ofNat 64 vkabErrDegenerate, ()) m) ∨
    (outPtr ≠ 0#64 ∧ sPtr ≠ 0#64 ∧
      ∃ (s : VkabSurfModel) (R : Mem 64 → Prop),
        (VkabGradOutSlot outPtr ⋆ R) m ∧ VkabSurfRoAt sPtr s m ∧
        (∀ mR, R mR → VkabSurfRoAt sPtr s mR) ∧
        ∀ (rc : BitVec 64) (m' : Mem 64),
          let ok := VkabSurfValid s ∧ vkabInCoord px.toInt ∧
            vkabInCoord py.toInt ∧ vkabInCoord pz.toInt
          (ok → rc = BitVec.ofNat 64 vkabOk ∧
            (VkabGradOutAt outPtr (vkabComputeGradOut s px.toInt py.toInt pz.toInt) ⋆ R) m') →
          (¬ ok → rc = BitVec.ofNat 64 vkabErrDegenerate ∧ m' = m) →
          Q (rc, ()) m')

/-- 9. `brep_vkab_classify_point_csg`: exact non-recursive bottom-up CSG DAG classifier. -/
@[expose] public def vkabClassifyPointCsgSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (solPtr, ptPtr, scrPtr, scrCap, outPtr, ()) m Q _ =>
    ((solPtr = 0#64 ∨ ptPtr = 0#64 ∨ scrPtr = 0#64 ∨ outPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkabErrDegenerate, ()) m) ∨
    (solPtr ≠ 0#64 ∧ ptPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      ∃ (sol : VkabSolidDescModel) (pt : VkabPt3Model) (R : Mem 64 → Prop),
        VkabSolidDescRoAt solPtr sol m ∧ VkabPt3RoAt ptPtr pt m ∧
        (∀ mR, R mR → VkabSolidDescRoAt solPtr sol mR ∧ VkabPt3RoAt ptPtr pt mR) ∧
        (sol.nodes.length ≤ scrCap.toNat →
          (VkabWord64Slots scrPtr sol.nodes.length ⋆ VkabWord64Slots outPtr 1 ⋆ R) m) ∧
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrDegenerate ∨
           rc = BitVec.ofNat 64 vkabErrCapacity) →
          (VkabSolidDescValid sol ∧ vkabInCoord pt.x ∧ vkabInCoord pt.y ∧ vkabInCoord pt.z ∧
            sol.nodes.length ≤ scrCap.toNat →
            rc = BitVec.ofNat 64 vkabOk ∧
            (VkabWord64Slots scrPtr sol.nodes.length ⋆
             cell64 outPtr (BitVec.ofNat 64 (vkabClassifyPointCsg sol pt)) ⋆ R) m') →
          (sol.nodes.length > scrCap.toNat ∧ 0 < sol.surfs.length ∧
            sol.surfs.length ≤ vkabMaxCount ∧ 0 < sol.nodes.length ∧
            sol.nodes.length ≤ vkabMaxNodes →
            rc = BitVec.ofNat 64 vkabErrCapacity ∧ m' = m) →
          (rc = BitVec.ofNat 64 vkabOk →
            VkabSolidDescValid sol ∧ vkabInCoord pt.x ∧ vkabInCoord pt.y ∧ vkabInCoord pt.z ∧
            sol.nodes.length ≤ scrCap.toNat ∧
            (VkabWord64Slots scrPtr sol.nodes.length ⋆
             cell64 outPtr (BitVec.ofNat 64 (vkabClassifyPointCsg sol pt)) ⋆ R) m') →
          Q (rc, ()) m')

/-- 10. `brep_vkab_ray_classify_point`: exact algebraic ray-casting parity & transversality. -/
@[expose] public def vkabRayClassifyPointSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (sPtr, nSurfs, hPtr, nHits, rayPtr, outPtr, ()) m Q _ =>
    ((sPtr = 0#64 ∨ rayPtr = 0#64 ∨ outPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkabErrDegenerate, ()) m) ∨
    (sPtr ≠ 0#64 ∧ rayPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      ∃ (surfs : List VkabSurfModel) (hits : List VkabRayHitModel)
        (ray : VkabRayQueryModel) (R : Mem 64 → Prop),
        surfs.length = nSurfs.toNat ∧ hits.length = nHits.toNat ∧
        (0 < hits.length → hPtr ≠ 0#64) ∧
        (VkabRayOutSlot outPtr ⋆ R) m ∧
        (∀ mR, R mR →
          VkabSurfRoArrayAt sPtr surfs mR ∧ VkabRayQueryRoAt rayPtr ray mR ∧
          ∀ (i : Nat) (hi : i < hits.length),
            VkabRayHitRoAt (hPtr + BitVec.ofNat 64 (64 * i)) (hits[i]'hi) mR) ∧
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrDegenerate) →
          (rc = BitVec.ofNat 64 vkabOk ↔ VkabRayClassifyValid surfs hits ray) →
          (rc = BitVec.ofNat 64 vkabOk →
            (VkabRayOutAt outPtr (vkabRayTrimHitCount hits % 2)
              (vkabRayTrimHitCount hits) ⋆ R) m') →
          Q (rc, ()) m')

/-- 11. `brep_vkab_check_trim_dcel2d`: capacity-guarded Stage V3 / DCEL2D trim validator. -/
@[expose] public def vkabCheckTrimDcel2DSpec : Spec [i64] [i64] :=
  fun (vPtr, ()) m Q _ =>
    (vPtr = 0#64 ∧ Q (BitVec.ofNat 64 vkabErrCertFail, ()) m) ∨
    (vPtr ≠ 0#64 ∧
      ∃ (eu : Dcel2DEulerModel) (hes : List Dcel2DHeModel) (cycs : List Dcel2DCycleModel)
        (heCap cycCap : Nat),
        VkabDcel2DViewRoAt vPtr eu hes cycs heCap cycCap m ∧
        ∀ rc : BitVec 64,
          (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrCapacity ∨
           rc = BitVec.ofNat 64 vkabErrCertFail) →
          (rc = BitVec.ofNat 64 vkabOk ↔
            VkabTrimDcel2DValid eu hes cycs ∧ eu.nHe ≤ heCap ∧ eu.nCycles ≤ cycCap) →
          Q (rc, ()) m)

/-- 12. `brep_vkab_detect_escalation`: Fast-Path (`0`) vs Total CAD Escalation bitmask. -/
@[expose] public def vkabDetectEscalationSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bPtr, nBr, vPtr, nVt, outPtr, ()) m Q _ =>
    (outPtr = 0#64 ∧ Q (BitVec.ofNat 64 vkabErrDegenerate, ()) m) ∨
    (outPtr ≠ 0#64 ∧
      ∃ (brs : List VkabSsiBranchInModel) (vts : List VkabVertInModel) (R : Mem 64 → Prop),
        brs.length = nBr.toNat ∧ vts.length = nVt.toNat ∧
        (0 < brs.length → bPtr ≠ 0#64) ∧ (0 < vts.length → vPtr ≠ 0#64) ∧
        (VkabWord64Slots outPtr 1 ⋆ R) m ∧
        (∀ mR, R mR →
          (∀ (i : Nat) (hi : i < brs.length),
            VkabSsiBranchInRoAt (bPtr + BitVec.ofNat 64 (32 * i)) (brs[i]'hi) mR) ∧
          (∀ (i : Nat) (hi : i < vts.length),
            VkabVertInRoAt (vPtr + BitVec.ofNat 64 (32 * i)) (vts[i]'hi) mR)) ∧
        let wf := brs.length ≤ vkabMaxCount ∧ vts.length ≤ vkabMaxCount ∧
          ∀ b ∈ brs, 1 ≤ b.maxJetOrd ∧ b.maxJetOrd ≤ atotalMaxJetOrd
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrDegenerate) →
          (rc = BitVec.ofNat 64 vkabOk ↔ wf) →
          (wf → (cell64 outPtr (BitVec.ofNat 64 (vkabEscalationMask brs vts)) ⋆ R) m') →
          (¬ wf → m' = m) →
          Q (rc, ()) m')

/-- 13. `brep_vkab_jet8_lt`: exact order-8 Plücker + Taylor/Puiseux jet strict comparator. -/
@[expose] public def vkabJet8LtSpec : Spec [i64, i64] [i64] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    ∃ a b : AtotalJetSectorModel,
      VkabJetSectorRoAt aPtr a m ∧ VkabJetSectorRoAt bPtr b m ∧
      atotalJetValid a ∧ atotalJetValid b ∧
      Q (if atotalJetLtBool a b then 1#64 else 0#64, ()) m

/-- 14. `brep_vkab_jet8_valid`: exact order-8 contact-jet sector validity predicate. -/
@[expose] public def vkabJet8ValidSpec : Spec [i64] [i64] :=
  fun (sPtr, ()) m Q _ =>
    ∃ s : AtotalJetSectorModel,
      VkabJetSectorRoAt sPtr s m ∧
      ∀ r : BitVec 64, (r = 1#64 ↔ atotalJetValid s) → (r = 0#64 ∨ r = 1#64) → Q (r, ()) m

/-- 15. `brep_vkab_sort_jet8_sectors`: in-place strict order-8 contact-jet insertion sort. -/
@[expose] public def vkabSortJet8SectorsSpec : Spec [i64, i64] [i64] :=
  fun (sPtr, n, ()) m Q _ =>
    (sPtr = 0#64 ∧ Q (BitVec.ofNat 64 vkabErrCertFail, ()) m) ∨
    (sPtr ≠ 0#64 ∧
      ∃ (xs : List AtotalJetSectorModel) (R : Mem 64 → Prop),
        xs.length = n.toNat ∧ (VkabJetSectorArrayAt sPtr xs ⋆ R) m ∧
        let allValid := ∀ (k : Nat) (hk : k < xs.length), atotalJetValid (xs[k]'hk)
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrCertFail) →
          (rc = BitVec.ofNat 64 vkabOk ↔
            2 ≤ xs.length ∧ xs.length ≤ atotalMaxSectors ∧ allValid ∧
            (atotalSortJetSectors xs).isSome = true) →
          (rc = BitVec.ofNat 64 vkabOk →
            ∃ ys : List AtotalJetSectorModel,
              atotalSortJetSectors xs = some ys ∧ (VkabJetSectorArrayAt sPtr ys ⋆ R) m') →
          (rc = BitVec.ofNat 64 vkabErrCertFail →
            ∃ ys : List AtotalJetSectorModel,
              ys.length = xs.length ∧ (VkabJetSectorArrayAt sPtr ys ⋆ R) m') →
          Q (rc, ()) m')

/-- 16. `brep_vkab_fast_build_cells_and_walls`: Fast-Path 3-cell complex & wall canceller. -/
@[expose] public def vkabFastBuildCellsAndWallsSpec : Spec [i64, i64] [i64] :=
  fun (inpPtr, outPtr, ()) m Q _ =>
    ((inpPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (BitVec.ofNat 64 vkabErrDegenerate, ()) m) ∨
    (inpPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      ∃ (solA solB : VkabSolidDescModel) (wits : List VkabCellWitnessModel)
        (patches : List VkabPatchInModel) (scrPtr cPtr poPtr bfPtr : BitVec 64)
        (scrCap op nSurfsAll cCap pCap bCap : Nat) (R : Mem 64 → Prop),
        VkabFastInRoAt inpPtr solA solB wits patches scrPtr scrCap op nSurfsAll m ∧
        (∀ mR, R mR → VkabFastInRoAt inpPtr solA solB wits patches scrPtr scrCap op nSurfsAll mR) ∧
        (VkabFastOutRegion outPtr cPtr poPtr bfPtr cCap pCap bCap wits.length patches.length ⋆
         VkabWord64Slots scrPtr scrCap ⋆ R) m ∧
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrDegenerate ∨
           rc = BitVec.ofNat 64 vkabErrCapacity ∨ rc = BitVec.ofNat 64 vkabErrCertFail) →
          VkabFastBuildPost rc outPtr cPtr poPtr bfPtr solA solB wits patches scrPtr
            scrCap op nSurfsAll cCap pCap bCap R m' →
          Q (rc, ()) m')

/-- 17. `brep_vkab_decompose_branch_pinches`: sort branch rings & emit `2k`-sheet manifold twins. -/
@[expose] public def vkabDecomposeBranchPinchesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (cPtr, nCells, bPtr, nBr, sPtr, outPtr, ()) m Q _ =>
    ((cPtr = 0#64 ∨ bPtr = 0#64 ∨ sPtr = 0#64 ∨ outPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkabErrCertFail, ()) m) ∨
    (cPtr ≠ 0#64 ∧ bPtr ≠ 0#64 ∧ sPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      ∃ (cells : List AtotalCadCell3Model) (brs : List AtotalBranchModel)
        (secs : List AtotalJetSectorModel) (twPtr : BitVec 64) (twCap : Nat) (R : Mem 64 → Prop),
        cells.length = nCells.toNat ∧ brs.length = nBr.toNat ∧
        (VkabJetSectorArrayAt sPtr secs ⋆ VkabPinchOutRegion outPtr twPtr twCap secs.length ⋆ R) m ∧
        (∀ mR, R mR →
          (∀ (i : Nat) (hi : i < cells.length),
            VkabAtotalCell3RoAt (cPtr + BitVec.ofNat 64 (64 * i)) (cells[i]'hi) mR) ∧
          (∀ (i : Nat) (hi : i < brs.length),
            VkabAtotalBranchRoAt (bPtr + BitVec.ofNat 64 (32 * i)) (brs[i]'hi) mR)) ∧
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrCapacity ∨
           rc = BitVec.ofNat 64 vkabErrCertFail) →
          VkabDecomposePinchesPost rc sPtr outPtr twPtr cells brs secs twCap R m' →
          Q (rc, ()) m')

/-- 18. `brep_vkab_cad_escalate_regularize`: 3D Collins CAD escalation & Requicha regularizer. -/
@[expose] public def vkabCadEscalateRegularizeSpec : Spec [i64, i64] [i64] :=
  fun (inpPtr, outPtr, ()) m Q _ =>
    ((inpPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (BitVec.ofNat 64 vkabErrDegenerate, ()) m) ∨
    (inpPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      ∃ (solA solB : VkabSolidDescModel) (base : List AtotalBaseCell2DModel)
        (wits : List VkabCellWitnessModel) (adjs : List AtotalCadAdjModel)
        (sheets : List AtotalSheetModel) (scrPtr cPtr bfPtr : BitVec 64)
        (scrCap op cCap bCap : Nat) (R : Mem 64 → Prop),
        VkabCadInRoAt inpPtr solA solB base wits adjs sheets scrPtr scrCap op m ∧
        (∀ mR, R mR → VkabCadInRoAt inpPtr solA solB base wits adjs sheets scrPtr scrCap op mR) ∧
        (VkabCadOutRegion outPtr cPtr bfPtr cCap bCap wits.length sheets.length ⋆
         VkabWord64Slots scrPtr scrCap ⋆ R) m ∧
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrDegenerate ∨
           rc = BitVec.ofNat 64 vkabErrCapacity ∨ rc = BitVec.ofNat 64 vkabErrCertFail) →
          VkabCadEscalatePost rc outPtr cPtr bfPtr scrPtr solA solB base wits adjs sheets
            scrCap op cCap bCap R m' →
          Q (rc, ()) m')

/-- 19. `brep_vkab_check_vertex_stars`: triple/high-valence vertex-star link balance (`∂(∂C)=0`). -/
@[expose] public def vkabCheckVertexStarsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cPtr, nCells, shPtr, nSheets, svPtr, ()) m Q _ =>
    ((cPtr = 0#64 ∨ shPtr = 0#64 ∨ svPtr = 0#64) ∧ Q (BitVec.ofNat 64 vkabErrCertFail, ()) m) ∨
    (cPtr ≠ 0#64 ∧ shPtr ≠ 0#64 ∧ svPtr ≠ 0#64 ∧
      ∃ (cells : List AtotalCadCell3Model) (sheets : List AtotalSheetModel)
        (verts : List AtotalVertStarModel) (incids : List AtotalVertIncidModel) (nBr : Nat),
        cells.length = nCells.toNat ∧ sheets.length = nSheets.toNat ∧
        (∀ (i : Nat) (hi : i < cells.length),
          VkabAtotalCell3RoAt (cPtr + BitVec.ofNat 64 (64 * i)) (cells[i]'hi) m) ∧
        (∀ (i : Nat) (hi : i < sheets.length),
          VkabAtotalSheetRoAt (shPtr + BitVec.ofNat 64 (32 * i)) (sheets[i]'hi) m) ∧
        VkabStarViewRoAt svPtr verts incids nBr m ∧
        ∀ rc : BitVec 64,
          (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrCertFail) →
          (rc = BitVec.ofNat 64 vkabOk ↔ VkabVertStarsOk cells sheets nBr verts incids) →
          Q (rc, ()) m)

/-- 20. `brep_vkab_emit_toponames`: persistent `TopoName` emitter with `DIFF`/`WR5` parity. -/
@[expose] public def vkabEmitTopoNamesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (linPtr, op, outPtr, cap, cntPtr, ()) m Q _ =>
    ((linPtr = 0#64 ∨ outPtr = 0#64 ∨ cntPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkabErrCertFail, ()) m) ∨
    (linPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ cntPtr ≠ 0#64 ∧
      ∃ (srcs : List VkabTopoNameModel) (isVoids : List Nat) (R : Mem 64 → Prop),
        VkabLineageInRoAt linPtr srcs isVoids m ∧
        (∀ mR, R mR → VkabLineageInRoAt linPtr srcs isVoids mR) ∧
        (srcs.length ≤ cap.toNat →
          (VkabTopoNameSlots outPtr srcs.length ⋆ VkabWord64Slots cntPtr 1 ⋆ R) m) ∧
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrCapacity ∨
           rc = BitVec.ofNat 64 vkabErrCertFail) →
          (op.toNat ≤ 2 ∧ srcs.length > cap.toNat ∧ srcs.length ≤ vkabMaxCount →
            rc = BitVec.ofNat 64 vkabErrCapacity ∧ m' = m) →
          (op.toNat ≤ 2 ∧ srcs.length ≤ cap.toNat →
            (rc = BitVec.ofNat 64 vkabOk ↔ VkabLineageValid srcs isVoids) ∧
            (rc = BitVec.ofNat 64 vkabOk →
              (VkabTopoNameArrayAt outPtr (vkabEmitTopoNames op.toNat srcs isVoids) ⋆
               cell64 cntPtr (BitVec.ofNat 64 srcs.length) ⋆ R) m')) →
          Q (rc, ()) m')

/-- Face-to-loop partition, `<= 1` outer loop, & single-cycle half-edge predicate. -/
@[expose] public def VkabShellFacesLoopsOk (sh : VkabShellModel) : Prop :=
  let h := sh.hdr
  (sh.faces.foldl (fun a x => a + x.loopCnt) 0 = h.nLoops) ∧
  (sh.loops.foldl (fun a x => a + x.heCnt) 0 = h.nHes) ∧
  (∀ (fi : Nat) (hfi : fi < sh.faces.length),
    let fc := sh.faces[fi]'hfi
    fc.faceId = fi ∧ fc.surfId < h.nSurfs ∧ fc.orient ≤ 1 ∧ 0 < fc.loopCnt ∧
    fc.loopStart = (sh.faces.take fi).foldl (fun a x => a + x.loopCnt) 0 ∧
    fc.loopStart + fc.loopCnt ≤ h.nLoops ∧
    (((List.range fc.loopCnt).filter fun k =>
      (sh.loops.getD (fc.loopStart + k) default).isOuter == 1).length ≤ 1) ∧
    ∀ k, k < fc.loopCnt →
      (sh.loops.getD (fc.loopStart + k) default).faceId = fi ∧
      (sh.loops.getD (fc.loopStart + k) default).isOuter ≤ 1) ∧
  (∀ (li : Nat) (hli : li < sh.loops.length),
    let lp := sh.loops[li]'hli
    0 < lp.heCnt ∧
    lp.heStart = (sh.loops.take li).foldl (fun a x => a + x.heCnt) 0 ∧
    lp.heStart + lp.heCnt ≤ h.nHes ∧ lp.faceId < h.nFaces ∧
    vkabWalkHeNext sh.hes lp.heStart lp.heCnt = lp.heStart ∧
    ∀ k, k < lp.heCnt →
      let cur := vkabWalkHeNext sh.hes lp.heStart k
      let he := sh.hes.getD cur default
      let nx := sh.hes.getD he.next default
      lp.heStart ≤ cur ∧ cur < lp.heStart + lp.heCnt ∧
      (0 < k → cur ≠ lp.heStart) ∧
      he.next < h.nHes ∧ he.prev < h.nHes ∧ he.loopId = li ∧
      he.shellId = (sh.faces.getD lp.faceId default).shellId ∧
      nx.prev = cur ∧ (sh.hes.getD he.prev default).next = cur ∧
      he.geomEdgeId < h.nEdges ∧ nx.geomEdgeId < h.nEdges ∧ he.sense ≤ 1 ∧ nx.sense ≤ 1 ∧
      vkabHeEndVert sh.edges he = vkabHeStartVert sh.edges nx)

/-- 21. `brep_vkab_check_shell_he_loops`: face/loop partition & single-cycle helper. -/
@[expose] public def vkabCheckShellHeLoopsSpec : Spec [i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, ()) m Q _ =>
    ∃ (sh : VkabShellModel) (caps : VkabShellCaps),
      VkabShellHdrRoAt hdrPtr sh.hdr m ∧ VkabShellBufsRoAt bufsPtr sh caps m ∧
      VkabShellCapsFit sh.hdr caps ∧
      0 < sh.hdr.nSurfs ∧ sh.hdr.nSurfs ≤ vkabMaxCount ∧
      0 < sh.hdr.nEdges ∧ sh.hdr.nEdges ≤ vkabMaxCount ∧
      0 < sh.hdr.nHes ∧ sh.hdr.nHes ≤ vkabMaxCount ∧
      0 < sh.hdr.nLoops ∧ sh.hdr.nLoops ≤ vkabMaxCount ∧
      0 < sh.hdr.nFaces ∧ sh.hdr.nFaces ≤ vkabMaxCount ∧
      ∀ rc : BitVec 64,
        (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrCertFail) →
        (rc = BitVec.ofNat 64 vkabOk ↔ VkabShellFacesLoopsOk sh) →
        Q (rc, ()) m

/-- 22. `brep_vkab_check_shell_loops`: partition, `WR5` void & single-cycle check. -/
@[expose] public def vkabCheckShellLoopsSpec : Spec [i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, ()) m Q _ =>
    ((hdrPtr = 0#64 ∨ bufsPtr = 0#64) ∧ Q (BitVec.ofNat 64 vkabErrCertFail, ()) m) ∨
    (hdrPtr ≠ 0#64 ∧ bufsPtr ≠ 0#64 ∧
      ∃ (sh : VkabShellModel) (caps : VkabShellCaps),
        VkabShellHdrRoAt hdrPtr sh.hdr m ∧ VkabShellBufsRoAt bufsPtr sh caps m ∧
        ∀ rc : BitVec 64,
          (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrCapacity ∨
           rc = BitVec.ofNat 64 vkabErrCertFail) →
          (rc = BitVec.ofNat 64 vkabOk ↔ VkabShellLoopsOk sh ∧ VkabShellCapsFit sh.hdr caps) →
          (¬ VkabShellCapsFit sh.hdr caps → rc ≠ BitVec.ofNat 64 vkabOk) →
          Q (rc, ()) m)

/-- 23. `brep_vkab_check_shell_watertight`: full post-production watertight & no-slit validator. -/
@[expose] public def vkabCheckShellWatertightSpec : Spec [i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, ()) m Q _ =>
    ((hdrPtr = 0#64 ∨ bufsPtr = 0#64) ∧ Q (BitVec.ofNat 64 vkabErrCertFail, ()) m) ∨
    (hdrPtr ≠ 0#64 ∧ bufsPtr ≠ 0#64 ∧
      ∃ (sh : VkabShellModel) (caps : VkabShellCaps),
        VkabShellHdrRoAt hdrPtr sh.hdr m ∧ VkabShellBufsRoAt bufsPtr sh caps m ∧
        ∀ rc : BitVec 64,
          (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrCapacity ∨
           rc = BitVec.ofNat 64 vkabErrCertFail) →
          (rc = BitVec.ofNat 64 vkabOk ↔ VkabShellWatertight sh ∧ VkabShellCapsFit sh.hdr caps) →
          (¬ VkabShellCapsFit sh.hdr caps → rc ≠ BitVec.ofNat 64 vkabOk) →
          Q (rc, ()) m)

/-- 24. `brep_vkab_pack_step_v3_geom`: pack vertices, B-spline pools, pcurves & edges. -/
@[expose] public def vkabPackStepV3GeomSpec : Spec [i64, i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, sbPtr, ()) m Q _ =>
    ∃ (sh : VkabShellModel) (srcCaps : VkabShellCaps)
      (vCap cCap kCap p2Cap pcCap eCap : Nat) (R : Mem 64 → Prop),
      VkabShellHdrRoAt hdrPtr sh.hdr m ∧ VkabShellBufsRoAt bufsPtr sh srcCaps m ∧
      (∀ mR, R mR → VkabShellHdrRoAt hdrPtr sh.hdr mR ∧ VkabShellBufsRoAt bufsPtr sh srcCaps mR) ∧
      VkabShellLoopsOk sh ∧ VkabShellCapsFit sh.hdr srcCaps ∧
      VkabStepGeomTargetAt sbPtr sh.hdr vCap cCap kCap p2Cap pcCap eCap R m ∧
      let fits := sh.hdr.nVerts ≤ vCap ∧ sh.hdr.nCtrlPts ≤ cCap ∧ sh.hdr.nKnots ≤ kCap ∧
        sh.hdr.nPcurvePts ≤ p2Cap ∧ sh.hdr.nPcurves ≤ pcCap ∧ sh.hdr.nEdges ≤ eCap
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (fits → rc = BitVec.ofNat 64 vkabOk ∧ VkabStepV3PackedGeomAt sbPtr sh R m') →
        (¬ fits → rc = BitVec.ofNat 64 vkabErrCapacity ∧ m' = m) →
        Q (rc, ()) m'

/-- 25. `brep_vkab_pack_step_v3_desc`: pack verified watertight shell into `BrepStepV3Desc`. -/
@[expose] public def vkabPackStepV3DescSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (hdrPtr, bufsPtr, sbPtr, stepFlags, descPtr, ()) m Q _ =>
    ((hdrPtr = 0#64 ∨ bufsPtr = 0#64 ∨ sbPtr = 0#64 ∨ descPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkabErrCertFail, ()) m) ∨
    (hdrPtr ≠ 0#64 ∧ bufsPtr ≠ 0#64 ∧ sbPtr ≠ 0#64 ∧ descPtr ≠ 0#64 ∧
      ∃ (sh : VkabShellModel) (srcCaps dstCaps : VkabShellCaps) (R : Mem 64 → Prop),
        VkabShellHdrRoAt hdrPtr sh.hdr m ∧ VkabShellBufsRoAt bufsPtr sh srcCaps m ∧
        (∀ mR, R mR → VkabShellHdrRoAt hdrPtr sh.hdr mR ∧ VkabShellBufsRoAt bufsPtr sh srcCaps mR) ∧
        VkabStepV3TargetRegion sbPtr descPtr sh.hdr dstCaps R m ∧
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = BitVec.ofNat 64 vkabOk ∨ rc = BitVec.ofNat 64 vkabErrCapacity ∨
           rc = BitVec.ofNat 64 vkabErrCertFail) →
          (rc = BitVec.ofNat 64 vkabOk ↔
            stepFlags.toNat ≤ vkabStepMaxFlags ∧ VkabShellWatertight sh ∧
            VkabShellCapsFit sh.hdr srcCaps ∧ VkabStepV3BufCapsFit sh.hdr dstCaps ∧
            VkabShellConesOk sh stepFlags.toNat) →
          (rc = BitVec.ofNat 64 vkabOk →
            (VkabStepV3PackedSceneAt descPtr sh stepFlags.toNat ⋆ R) m') →
          Q (rc, ()) m')

/-- Helper CPS stage-2 continuation for `brep_vkab_run_analytic_bool` (`TopoName` + `StepV3`). -/
@[expose] public def VkabPipelineTailCont
    (ctxPtr : BitVec 64) (op stepFlags nSsiBr nSsiVt nAtBr topoCap : Nat)
    (ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
     linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP : BitVec 64)
    (Q : Cont [i64]) (m : Mem 64) : Prop :=
  VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
    ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
    linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP m ∧
  if linInP = 0#64 then
    ∃ R : Mem 64 → Prop, (VkabWord64Slots topoCntP 1 ⋆ R) m ∧
      ∀ m1, (cell64 topoCntP 0#64 ⋆ R) m1 →
        VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
          ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
          linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP m1 ∧
        vkabPackStepV3DescSpec (shHdrP, shBufsP, stBufsP, BitVec.ofNat 64 stepFlags, stDescP, ())
          m1 Q (fun _ _ _ _ => False)
  else
    vkabEmitTopoNamesSpec (linInP, BitVec.ofNat 64 op, topoOutP, BitVec.ofNat 64 topoCap,
      topoCntP, ()) m
      (fun (rcT, ()) m1 =>
        if rcT = BitVec.ofNat 64 vkabOk then
          VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
            ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
            linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP m1 ∧
          vkabPackStepV3DescSpec (shHdrP, shBufsP, stBufsP, BitVec.ofNat 64 stepFlags, stDescP, ())
            m1 Q (fun _ _ _ _ => False)
        else Q (rcT, ()) m1)
      (fun _ _ _ _ => False)

/-- 26. `brep_vkab_run_analytic_bool`: top-level 1-GPR-arg verified total Boolean orchestrator. -/
@[expose] public def vkabRunAnalyticBoolSpec : Spec [i64] [i64] :=
  fun (ctxPtr, ()) m Q _ =>
    (ctxPtr = 0#64 ∧ Q (BitVec.ofNat 64 vkabErrDegenerate, ()) m) ∨
    (ctxPtr ≠ 0#64 ∧
      ∃ (op stepFlags nSsiBr nSsiVt nAtBr topoCap : Nat)
        (ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
         linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP : BitVec 64),
        VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
          ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
          linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP m ∧
        (((op > 2 ∨ escOutP = 0#64 ∨ topoCntP = 0#64) ∧
            Q (BitVec.ofNat 64 vkabErrDegenerate, ()) m) ∨
         (op ≤ 2 ∧ escOutP ≠ 0#64 ∧ topoCntP ≠ 0#64 ∧
          vkabDetectEscalationSpec
            (ssiBrP, BitVec.ofNat 64 nSsiBr, ssiVtP, BitVec.ofNat 64 nSsiVt, escOutP, ()) m
            (fun (rc0, ()) m1 =>
              if rc0 = BitVec.ofNat 64 vkabOk then
                ∃ esc : BitVec 64, loadVal m1 i64 escOutP = some esc ∧
                VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                  ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
                  linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP m1 ∧
                if esc = 0#64 then
                  let fastCont :=
                    vkabFastBuildCellsAndWallsSpec (fastInP, fastOutP, ()) m1
                      (fun (rcF, ()) m2 =>
                        if rcF = BitVec.ofNat 64 vkabOk then
                          VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                            ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP
                            starP linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP
                            Q m2
                        else Q (rcF, ()) m2)
                      (fun _ _ _ _ => False)
                  if fastInP = 0#64 then fastCont
                  else
                    ∃ fOp : BitVec 64, loadVal m1 i64 (fastInP + 64#64) = some fOp ∧
                      if fOp ≠ BitVec.ofNat 64 op then
                        Q (BitVec.ofNat 64 vkabErrCertFail, ()) m1
                      else fastCont
                else
                  let cadCont :=
                    vkabCadEscalateRegularizeSpec (cadInP, cadOutP, ()) m1
                      (fun (rcC, ()) m2 =>
                        if rcC = BitVec.ofNat 64 vkabOk then
                          ∃ c3P nCells shP nSh : BitVec 64,
                            loadVal m2 i64 cadOutP = some c3P ∧
                            loadVal m2 i64 (cadInP + 40#64) = some nCells ∧
                            loadVal m2 i64 (cadInP + 64#64) = some shP ∧
                            loadVal m2 i64 (cadInP + 72#64) = some nSh ∧
                            VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                              ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP
                              starP linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP
                              m2 ∧
                            let afterPinch (m3 : Mem 64) : Prop :=
                              loadVal m3 i64 cadOutP = some c3P ∧
                              loadVal m3 i64 (cadInP + 40#64) = some nCells ∧
                              loadVal m3 i64 (cadInP + 64#64) = some shP ∧
                              loadVal m3 i64 (cadInP + 72#64) = some nSh ∧
                              VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                                ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP
                                pinchOutP starP linInP topoOutP shHdrP shBufsP stBufsP stDescP
                                escOutP topoCntP m3 ∧
                              if starP ≠ 0#64 ∧ nSh ≠ 0#64 then
                                vkabCheckVertexStarsSpec (c3P, nCells, shP, nSh, starP, ()) m3
                                  (fun (rcS, ()) m4 =>
                                    if rcS = BitVec.ofNat 64 vkabOk then
                                      VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr
                                        topoCap ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP
                                        atBrP atSecP pinchOutP starP linInP topoOutP shHdrP
                                        shBufsP stBufsP stDescP escOutP topoCntP Q m4
                                    else Q (rcS, ()) m4)
                                  (fun _ _ _ _ => False)
                              else
                                VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr
                                  topoCap ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP
                                  atSecP pinchOutP starP linInP topoOutP shHdrP shBufsP stBufsP
                                  stDescP escOutP topoCntP Q m3
                            if nAtBr = 0 then afterPinch m2
                            else
                              vkabDecomposeBranchPinchesSpec
                                (c3P, nCells, atBrP, BitVec.ofNat 64 nAtBr, atSecP, pinchOutP, ())
                                m2
                                (fun (rcP, ()) m3 =>
                                  if rcP = BitVec.ofNat 64 vkabOk then afterPinch m3
                                  else Q (rcP, ()) m3)
                                (fun _ _ _ _ => False)
                        else Q (rcC, ()) m2)
                      (fun _ _ _ _ => False)
                  if cadInP = 0#64 then cadCont
                  else
                    ∃ cOp : BitVec 64, loadVal m1 i64 (cadInP + 96#64) = some cOp ∧
                      if cOp ≠ BitVec.ofNat 64 op then
                        Q (BitVec.ofNat 64 vkabErrCertFail, ()) m1
                      else cadCont
              else Q (rc0, ()) m1)
            (fun _ _ _ _ => False))))

/-! ## 6. Canonical 26-Entry Spec Table (Matching `brepVKernelAnalyticBoolMod.fns` Order) -/

/-- Exact canonical `SpecEntry` table for all `26` functions in `brepVKernelAnalyticBoolMod`. -/
@[expose] public def vkabSpecs : List SpecEntry :=
  [ ⟨"brep_vkab_umul64_hi", [i64, i64], [i64], vkabUmul64HiSpec, false⟩
  , ⟨"brep_vkab_mul128_hi", [i64, i64], [i64], vkabMul128HiSpec, false⟩
  , ⟨"brep_vkab_mul_u64_i64_hi", [i64, i64], [i64], vkabMulU64I64HiSpec, false⟩
  , ⟨"brep_vkab_cmp_mul128", [i64, i64, i64, i64], [i64], vkabCmpMul128Spec, false⟩
  , ⟨"brep_vkab_i128_add_mul64", [i64, i64, i64, i64], [i64], vkabI128AddMul64Spec, false⟩
  , ⟨"brep_vkab_check_surf", [i64], [i64], vkabCheckSurfSpec, false⟩
  , ⟨"brep_vkab_eval_surf_sign", [i64, i64, i64, i64, i64], [i64], vkabEvalSurfSignSpec, false⟩
  , ⟨"brep_vkab_eval_surf_grad", [i64, i64, i64, i64, i64], [i64], vkabEvalSurfGradSpec, false⟩
  , ⟨"brep_vkab_classify_point_csg", [i64, i64, i64, i64, i64], [i64],
      vkabClassifyPointCsgSpec, false⟩
  , ⟨"brep_vkab_ray_classify_point", [i64, i64, i64, i64, i64, i64], [i64],
      vkabRayClassifyPointSpec, false⟩
  , ⟨"brep_vkab_check_trim_dcel2d", [i64], [i64], vkabCheckTrimDcel2DSpec, false⟩
  , ⟨"brep_vkab_detect_escalation", [i64, i64, i64, i64, i64], [i64],
      vkabDetectEscalationSpec, false⟩
  , ⟨"brep_vkab_jet8_lt", [i64, i64], [i64], vkabJet8LtSpec, false⟩
  , ⟨"brep_vkab_jet8_valid", [i64], [i64], vkabJet8ValidSpec, false⟩
  , ⟨"brep_vkab_sort_jet8_sectors", [i64, i64], [i64], vkabSortJet8SectorsSpec, false⟩
  , ⟨"brep_vkab_fast_build_cells_and_walls", [i64, i64], [i64],
      vkabFastBuildCellsAndWallsSpec, false⟩
  , ⟨"brep_vkab_decompose_branch_pinches", [i64, i64, i64, i64, i64, i64], [i64],
      vkabDecomposeBranchPinchesSpec, false⟩
  , ⟨"brep_vkab_cad_escalate_regularize", [i64, i64], [i64],
      vkabCadEscalateRegularizeSpec, false⟩
  , ⟨"brep_vkab_check_vertex_stars", [i64, i64, i64, i64, i64], [i64],
      vkabCheckVertexStarsSpec, false⟩
  , ⟨"brep_vkab_emit_toponames", [i64, i64, i64, i64, i64], [i64], vkabEmitTopoNamesSpec, false⟩
  , ⟨"brep_vkab_check_shell_he_loops", [i64, i64], [i64], vkabCheckShellHeLoopsSpec, false⟩
  , ⟨"brep_vkab_check_shell_loops", [i64, i64], [i64], vkabCheckShellLoopsSpec, false⟩
  , ⟨"brep_vkab_check_shell_watertight", [i64, i64], [i64], vkabCheckShellWatertightSpec, false⟩
  , ⟨"brep_vkab_pack_step_v3_geom", [i64, i64, i64], [i64], vkabPackStepV3GeomSpec, false⟩
  , ⟨"brep_vkab_pack_step_v3_desc", [i64, i64, i64, i64, i64], [i64],
      vkabPackStepV3DescSpec, false⟩
  , ⟨"brep_vkab_run_analytic_bool", [i64], [i64], vkabRunAnalyticBoolSpec, false⟩ ]

end LeanQbe.T.Examples.BRep.Spec
